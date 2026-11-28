# `make p` — the notes' PDFs, pictures and all.
#
# NOT a lake target.  `lakefile.toml` has no script section, and a lake script would have to shell
# out to `typst` anyway: typst is not a Lean artefact and lake would not know when to rerun it.
# Lake's half of this is `diag-export`, which make calls below.
#
# THREE notes: allegory-axioms states the laws, algprog-companion follows Bird & de Moor's chapters,
# allegory2 works the proofs.  They share diag/note-style.typ, and all are compiled by `make p` — a
# split whose second half only builds when someone remembers to name it is a split that rots.
# `./scripts/note-files` is the one list of them; nothing here names a note's path.

TYP   := $(shell ./scripts/note-files --roots)
PDF   := $(TYP:.typ=.pdf)
LEAN  := $(wildcard diag/*.lean diag/tool/*.lean)
BOOK  := Freyd.lean $(wildcard AOP/*.lean Freyd/*.lean Freyd/tool/*.lean leet/*.lean rel/*.lean)
# One file standing for all of diag/generated: `diag-regen` deletes and rewrites the pictures
# themselves, so nothing in there can be a prerequisite by name.
STAMP := diag/generated/.drawn
DB    := .lake/build/refactor-index.db

# ONE CHAPTER, ONE VARIABLE: `make c CH=13`, `make cite CH=13`, `make panels CH=13` compile,
# query and scan chapter 13's file and nothing else — the whole note costs about 24 GiB and 35s of
# layout and every gate paid it.  `CH` is EXPORTED, so `./scripts/cd-check` and every python gate
# resolve the same chapter from the environment and need no flag of their own;
# `scripts/notesplit.py`'s `note_root` is the one resolution behind all of them.
# `make ch N=13` is the same variable under the name that target has always taken.
# A chapter that does not exist STOPS make here, naming it: a gate that fell back to the whole book
# would check something else and exit 0.
#
# ONE NOTE, ONE VARIABLE, the same way: `NOTE` names a split note — `axioms` (the default) or `aop`,
# the companion — and every chapter gate reads it from the environment, so `make c NOTE=aop CH=7` is
# chapter 7 of the companion.  An unknown name STOPS make here, naming the notes there are.
NOTE ?= axioms
export NOTE
NOTEROOT := $(shell ./scripts/note-files --root)
ifneq ($(words $(NOTEROOT)),1)
$(error NOTE=$(NOTE): ./scripts/note-files --root named no note — its message is above)
endif
# The pdfs of the split notes, one per name, for the gates `make p` runs once per note.
NOTENAMES := $(shell ./scripts/note-files --names)
# The displays both split notes place, bound once here: it is `#import`ed, so no include walk sees it.
SHARED := diag/shared-laws.typ
CH ?= $(N)
export CH
ifeq ($(strip $(CH)),)
NOTESRC := $(NOTEROOT)
CITESRC := $(TYP) $(SHARED)
else
# The resolver's own message goes to make's stderr, naming the chapters there are; it prints no path
# when it fails, and one file when it succeeds, so anything else stops make here.
NOTESRC := $(shell ./scripts/note-files --ch $(CH))
CITESRC := $(NOTESRC)
ifneq ($(words $(NOTESRC)),1)
$(error CH=$(CH): ./scripts/note-files --ch $(CH) named no chapter file — its message is above)
endif
endif
NOTEPDF := $(NOTESRC:.typ=.pdf)
# $(NOTE)'s own title, off its root's `#show: conf.with(title: "...")` line — a chapter compiled
# alone takes it as `--input title=`, so it never falls back to a sibling note's default.
NOTETITLE := $(shell ./scripts/note-files --title)

# A LAYOUT IS THE MEMORY: one chapter peaks at 7 GiB and the whole note at 24, on a machine with 30.
# Chapters share the lock and the whole note takes it alone, so three agents' chapter gates run side
# by side and none of them meets a whole-note compile.  HERE and not in the caller: a second `flock`
# wrapped around `make` holds the file on another descriptor and the two wait on each other forever.
LOCK := flock $(if $(strip $(CH)),-s,-x) $(HOME)/.cache/freyd-note.lock

.PHONY: pdf p c w labels links cite binders panels cd-check cover books v exe ref-ids section-fit

# ONE link of the exe before the gates fan out.  Under `-j` the stamp, `panels` and `$(DB)` each ran
# their own `lake build`, and two of them linking `diag-export` at once left one reading the binary
# the other was replacing: "no such file or directory: .lake/build/bin/diag-export".  Order-only
# (`| exe`) so the exe's timestamp never makes the others rebuild.
exe:
	./scripts/cap lake build diag-export diag.StrDiagNames

# The typst compile is UNCONDITIONAL, and only the redraw behind it is gated.  An edit that lands in
# the same second as the last build is invisible to make's mtime comparison, and `make p` answering
# "nothing to be done" while the PDF still shows the old page is a worse trade than one second of
# typst.  The expensive half — a Lean elaboration per picture — is what `$(STAMP)` protects.
# No `--root`: typst's default root is the input file's own directory, and every import the two
# notes make now lives inside diag/.  The flag was here while allegory-axioms borrowed the zigzag
# box and wires from notation_as_a_tool_of_thought_adjunction.typ at the repository root; §1 carries
# its own copy of those, so nothing reaches above diag/ any more.
# The note is indexed RIGHT AFTER its compile (`book grep -b axioms`, `book pic`), so the index never
# lags the PDF; `embed` stays in `books` — nobody `sim`s the note between two edits of it.
# `.WAIT`: the stamp's redraw DELETES and rewrites every picture, and under `-j` `cd-check` compiled the
# note while that was half done — an old-format panel beside a new `cdpanel.typ` — and `panels` redrew
# a file the full redraw had just deleted.  Everything right of the stamp waits for it.
p: $(STAMP) .WAIT panels cite
	@test -z "$(strip $(CH))" || { echo "make p is the whole book, both notes and the book index:" \
	  " one chapter is 'make ch N=$(CH)' for its pdf and 'make c CH=$(CH)' for its gates"; exit 1; }
# The WHOLE repository: every other gate builds only what `diag-export` imports, so a module
# nothing draws from can be broken with all of them green.
	./scripts/cap lake build
	for n in $(NOTENAMES); do $(MAKE) section-fit NOTE=$$n CH= || exit 1; done
	for t in $(TYP); do $(LOCK) ./scripts/typst-run .lake/build/typst-run/$$(basename $$t .typ).log compile $$t $${t%.typ}.pdf || exit 1; done
	for n in $(NOTENAMES); do NOTE=$$n ./scripts/labelfit && NOTE=$$n ./scripts/dispfit || exit 1; done
	./scripts/inkfit
	for n in $(NOTENAMES); do NOTE=$$n ./scripts/cd-check || exit 1; done
	./scripts/book ingest $(foreach n,$(NOTENAMES),$(basename $(shell NOTE=$(n) ./scripts/note-files --root)).pdf)

# No two labels inside one panel may touch, and ink stays inside its frame, measured off the
# COMPILED page.  It needs the PDF, so unlike its neighbours it pays a typst compile when the note
# is newer; `p` calls it straight after its own compile instead, and pays nothing extra.
# Both read `CH` themselves, so they measure the CHAPTER's pages when one is named: the page
# numbers they report are then the chapter pdf's, which is the file the author has open.
labels: $(NOTEPDF)
	./scripts/labelfit
	./scripts/inkfit
	./scripts/dispfit

# Every internal link of the compiled note lands on the row it names: a link off its row sends the
# reader to the page top, and nothing else shows it.  `make links NOTE=aop` is the companion.
links: $(NOTEPDF)
	./scripts/linkcheck $(NOTEPDF)

# `--root .`: a chapter sits one directory below the prelude it imports, and the note's own imports
# resolve the same either way.
# `| panels`: a name just written into the note has no file until `panels` draws it, and under a
# parallel make the compile started first and failed on the missing include.
# FORCE, and `typst-compile` decides: `panels` rewrites files under diag/generated that no rule can
# name, so an mtime test left a chapter pdf showing the old pictures after an exporter change; the
# script compares the CONTENT of every file the last compile read.
$(NOTEPDF): FORCE | panels ref-ids section-fit
	$(LOCK) ./scripts/typst-compile $(NOTESRC) $@ --input title="$(NOTETITLE)" --input refs=/$(REFIDS)
FORCE:

# THE WHOLE NOTE'S PDF in one typst run, no gates: `make pdf NOTE=aop` is the whole companion, so its
# section page breaks (`section-breaks`) are laid out once over the book instead of per joined chapter pdf.
pdf: $(NOTEPDF)
	@test -z "$(strip $(CH))" || { echo "make pdf is the whole note; one chapter is 'make c CH=$(CH)'"; exit 1; }

# The notes' `lean:<decl>@<key>` markers against the statements they cite.  BEFORE the typst compile:
# a note whose display has drifted from its Lean proof should not produce a PDF that looks fine.
cite: $(DB)
	./scripts/cite-check $(CITESRC)
ifeq ($(NOTE),aop)
cite: binders
endif

# Collections are `xs` (a collection of collections `xss`) and a membership's element is named after its
# collection, in every declaration the companion note draws; the rule is AOP's, so only `NOTE=aop` runs it.
# The lists are `diag-export --list`'s, i.e. exactly the declarations the note's selectors name.
# A PREREQUISITE, not a `$(MAKE) binders` sub-make, so it orders against the parent's goals under `-j`:
# the listing compiles the note, so it waits for `ref-ids` to draw the `#import`s (a new `.calc` failed
# "file not found" on the first run), and for `panels`, whose listing writes the same typst-run log.
BINDERLISTS := .lake/build/binder-lists
binders: $(DB) | ref-ids panels
	mkdir -p $(BINDERLISTS)
	./scripts/diag-export --prepared --list $(BINDERLISTS) lean-panel lean-circuit lean-walk lean-cd lean-graph lean-formula lean-cited lean-type lean-value
	./scripts/cap lake env lean --run diag/tool/BinderNames.lean $(BINDERLISTS)/*

# The displays that carry NO `lean:` marker, each with the statements worth reading against it.
# A PROMPT, not a check: it never passes or fails and nothing depends on it, because what it asks
# for — is this display the same claim as that theorem? — only a person can answer.  `--unmarked`
# for the work left, `--label X` for one display.
cover: $(DB)
	./scripts/cite-cover $(CITESRC)

# The reference PDFs as text: `./scripts/book find 3.1a IntroString`, `book grep`, `book page`.
# NO prerequisites and no `book-index.db` target: the PDFs are downloads, not build products, so
# mtimes say nothing about them; `ingest` hashes each file and re-reads only what changed (~1 s).
# `embed` is likewise incremental — it vectorises only paragraphs `vec_para` has no row for.
books:
	./scripts/book ingest
	./scripts/book embed

# Every picture the notes draw and have no file for — a `#lean(...)` selector, or an `#import` — drawn
# from LEAN.  The NOTE is the list of obligations, so adding a picture is writing its name in the note
# and nothing else; a name already drawn is left alone unless its statement, a theorem it cites or
# the exporter changed since (`diag-export --stale`), which is what keeps this in the edit loop.
# AFTER `ref-ids`: a chapter listed alone requests what it cites from another chapter through that
# file, so a formula it only cites is drawn by its own gate, not by the next whole-book run.
panels: ref-ids | exe
	./scripts/diag-regen --missing --listed

# Every commutative panel of `diag/cd-panels.txt`, redrawn from LEAN and held to the drawing in the
# note it answers.  The PANELS are the obligations, and so are the note's reference drawings: one
# that no panel names fails here rather than sitting unchecked.
# `panels`, NOT `$(STAMP)`: the gate exports its own commutative panels and only COMPILES the note, so
# it needs every import to exist and none to be fresh — the stamp redrew all 500 pictures of every
# route, five minutes under the note lock, in front of a check that takes thirteen seconds.
cd-check: panels
	./scripts/cd-check

# A REFERENCE TO A LAW TABLE IN ANOTHER CHAPTER: a chapter compiled alone holds none of that chapter's
# tables, so its own compile cannot tell a table from a display.  The root is queried in list mode (no
# picture read) and `conf` stops on every `<table-ref>` it records, naming the page and the display.
# The same query writes what every reference printed, `[label, id]`, for a chapter compiled alone to
# print another chapter's label as the whole note does; replaced only on change, so the chapter's
# compile cache (`typst-compile`, which hashes this file as a read) stays valid.
# The `#import`s are drawn first: the query compiles every chapter, and one whose import has no file
# yet does not compile.  `CH=` (the whole book) because the query compiles EVERY chapter, while a bare
# `CH=N` would narrow `--imports` to chapter N's and leave another chapter's import undrawn.  `REFIDS` is exported for `panels`' chapter listing (`diag-export --list`).
REFIDS := .lake/build/ref-ids-$(NOTE).json
export REFIDS
ref-ids: | exe
	CH= ./scripts/diag-regen --missing --imports
	$(LOCK) ./scripts/typst-run .lake/build/ref-ids-$(NOTE).log query --root . --input list=1 --input title="$(NOTETITLE)" $(NOTEROOT) '<ref-id>' --field value > $(REFIDS).new
	if cmp -s $(REFIDS).new $(REFIDS); then rm $(REFIDS).new; else mv $(REFIDS).new $(REFIDS); fi

# A SECTION STAYS ON THE CURRENT PAGE WHEN IT FITS (`section-breaks`, diag/note-style.typ), and whether it
# fits is decided HERE, before the compile: deciding it inside the layout left the companion unconverged.
# The query lays the note out with every section opening a page and records the page of each section's
# start and end; equal pages mean the section is at most a page tall.  `CH` narrows it to one chapter
# (same page size, so the same verdict); entries are merged, keyed by the section's source, under a lock
# of their own so parallel chapter gates do not lose each other's.  One file for every note: a compile
# reads it by a path inside diag/, which every root reaches.
# `| panels`: the query compiles the note, and a picture not drawn yet is a missing include (a parallel make raced it).
SECFIT := diag/generated/section-fit.json
#
# ONE SECTION PER TYPST PROCESS (`scripts/section-fit`): the whole companion laid out in one process reached 19 GB,
# and every section opens a page here, so a section's verdict depends on its own content alone.  A section whose
# content and dependencies are unchanged since its verdict is skipped.  The lock is shared: no run is a whole note.
SFCHAPTERS := $(if $(strip $(CH)),echo $(CH),./scripts/note-files --chapters)
section-fit: | ref-ids panels
	mkdir -p .lake/build/section-fit-$(NOTE)
	$(SFCHAPTERS) > .lake/build/section-fit-$(NOTE)/chapters && xargs -n1 ./scripts/note-files --ch < .lake/build/section-fit-$(NOTE)/chapters > .lake/build/section-fit-$(NOTE)/files
	flock -s $(HOME)/.cache/freyd-note.lock xargs ./scripts/section-fit "$(NOTETITLE)" /$(REFIDS) < .lake/build/section-fit-$(NOTE)/files

# The sub-second edit loop: everything `make p` checks, with neither typst compile nor `book ingest`.
# Those two are 26s of layout for the PDF itself; nothing here needs a rendered page.
c: panels labels cite cd-check ref-ids

# One section rendered to a fixed path, for the edit-and-look loop; the whole note is `make p`.
# No viewer is launched: the author keeps diag/.view.pdf open and it reloads itself.
v:
	./scripts/note-view $(NOTESRC) $(SEC)

# `make w` — recompile on every save, with the viewer following along.  `typst watch` follows the
# note's imports, so a redrawn picture in diag/generated rebuilds too, and zathura reloads a file
# that changed under it IN PLACE, keeping the page and scroll position.  Chrome does not, which is
# why this is not a browser.  Ctrl-C closes both.
#
# ONE note at a time: `typst watch` takes one input, and watching the pair would need two watchers
# and two viewers.  `make w NOTE=aop` for the companion.

# ONE CHAPTER'S PDF: `make ch N=13`.  N is the number the chapter's header declares, which
# is the number its displays already carry (`13.4.3c` is in chapter 13); `CH ?= $(N)` at the top of
# this file makes it the same variable every gate takes, and `./scripts/note-files --ch` the one
# thing that turns it into a file, so a renamed heading needs no edit here.
ch: ref-ids section-fit
	@test -n "$(strip $(CH))" || { echo "make ch N=13 — the number the chapter's header declares"; exit 1; }
	$(LOCK) ./scripts/typst-run .lake/build/typst-run/ch-$(NOTE)-$(CH).log compile --root . --input title="$(NOTETITLE)" --input refs=/$(REFIDS) $(NOTESRC) $(NOTEPDF)

w: p
	@zathura $(NOTEROOT:.typ=.pdf) & \
	  v=$$!; trap "kill $$v 2>/dev/null" EXIT INT TERM; \
	  typst watch $(NOTEROOT) $(NOTEROOT:.typ=.pdf)

# The pictures are exported from the Lean STATEMENTS, so only the Lean makes them stale.  NOT the
# note: `diag-regen` reads its list off the note's imports, but editing prose changes no picture,
# and hanging the redraw on the note put a whole Lean elaboration behind every typo fix.  Add an
# import and the typst compile says which file is missing.
# `$(BOOK)` too, and not `$(LEAN)` alone: the statements drawn are the library's — AOP, Freyd, rel
# — so an edit to the declaration a picture is exported FROM left the picture at what it said.
$(STAMP): $(LEAN) $(BOOK) | exe
	./scripts/diag-regen
	@touch $@

# The index carries the statement keys the markers are checked against, so it is stale the moment any
# Lean source is.  Re-extraction is per module — one edited file costs seconds, not the full 84.
# UNCONDITIONAL: `scripts/diag-export` re-indexes after building only the exe's imports, so the db's
# mtime says nothing about a module nothing draws from; lake and the index each skip what is current.
$(DB): FORCE | exe
	./scripts/cap lake build
	./scripts/lean-refactor index
