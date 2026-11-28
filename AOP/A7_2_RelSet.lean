/-
  Bird & de Moor §7.1-7.2 in the set model: `Λ`, `est` and `E` read pointwise, and `+`
  distributes over `≤`.

  `AOP.A7_2` states `Distributes` abstractly and proves Theorem 7.1 from it.  The INSTANCE the
  book reads the definition by — the minimum of a sum is the sum of the minima — is a concrete
  construction, so it needs a concrete allegory and lives here rather than dragging the §6.1 set
  model into the abstract §7.2 module.

  This is also the earliest module in which `est` (§7.1) and `Rel(Set)` (§6.1) meet, so the
  pointwise readings of `Λ`, `est` and `E` are proved here once; §7.4's Horner example and every
  later case study read them from here rather than each carrying its own.
-/
module

public import AOP.A7_2
public import AOP.A6_ConsList
public import AOP.A2_6
import AOP.A4_2
import AOP.A6_1_OrdRelSet

namespace Freyd.Alg.RelSet
open PowerAllegory

/-! ## Concrete Rel(Set) helpers: `Λ` is the classifier, and `est` pointwise -/

/-- In Rel(Set) the transpose `Λ` is the concrete `classifier` (graph of `x ↦ {y | R x y}`):
    both are maps whose composition with `∋` is `R`, and that map is unique. -/
public theorem Λ_eq_classifier {B C : RelSet.{0}} (R : C ⟶ B) : Λ R = classifier R :=
  ((Λ_UP R (f := classifier R) (graph_map _)).mpr (classifier_comp_eps R)).symm

/-- Pointwise form of `est` in Rel(Set): `w` is a `est R`-choice of the set `P` iff
    `w ∈ P` and `w` `R`-dominates every member `z ∈ P` (`R w z`). -/
public theorem est_apply {A : RelSet.{0}} (R : A ⟶ A)
    (P : (P A).carrier) (w : A.carrier) :
    (est R) P w ↔ P w ∧ ∀ z, P z → R w z := Iff.rfl

/-- Pointwise form of `Λ T ≫ est R` ((7.5) unbundled): `w` is an `est R`-choice over the
    `T`-image of `x` iff `T x w` and `w` `R`-dominates every `T`-image `z` of `x`. -/
public theorem Λ_comp_est_apply {B A : RelSet.{0}} (T : B ⟶ A) (R : A ⟶ A) (x : B.carrier)
    (w : A.carrier) : (Λ T ≫ est R) x w ↔ T x w ∧ ∀ z, T x z → R w z := by
  rw [Λ_eq_classifier]
  constructor
  · rintro ⟨P, hP, hest⟩
    have hPeq : P = fun v => T x v := hP
    subst hPeq
    exact (est_apply R _ w).mp hest
  · rintro ⟨hT, hall⟩
    exact ⟨fun v => T x v, rfl, (est_apply R _ w).mpr ⟨hT, hall⟩⟩

/-- Pointwise form of `E R` in Rel(Set): the `E R`-image of a set `P` is the set of all
    `R`-images of its members. -/
public theorem existsImage_apply {A B : RelSet.{0}} (R : A ⟶ B) (xs : (pow A).carrier)
    (ys : (pow B).carrier) : existsImage R xs ys ↔ ys = fun y => ∃ x, xs x ∧ R x y := by
  show Λ (epsRel A ≫ R) xs ys ↔ _
  rw [Λ_eq_classifier]
  exact Iff.rfl

/-- `(∋R)/∋` read pointwise: every member of `ys` is reached from `xs`. -/
public theorem powrel_reading_reached {A B : RelSet.{0}} (R : A ⟶ B) (xs : (pow A).carrier)
    (ys : (pow B).carrier) : ((∋ A ≫ R) / ∋ B) xs ys ↔ ∀ y, ys y → ∃ x, xs x ∧ R x y := Iff.rfl

/-- `(∋/(∋R))°` read pointwise: every element reached from `xs` is in `ys`. -/
public theorem powrel_reading_closed {A B : RelSet.{0}} (R : A ⟶ B) (xs : (pow A).carrier)
    (ys : (pow B).carrier) : (∋ B / (∋ A ≫ R))° xs ys ↔ ∀ y, (∃ x, xs x ∧ R x y) → ys y := Iff.rfl

/-- `((∋R°)/∋)°` read pointwise: every member of `xs` reaches into `ys`. -/
public theorem powrel_reading_reaches {A B : RelSet.{0}} (R : A ⟶ B) (xs : (pow A).carrier)
    (ys : (pow B).carrier) : ((∋ B ≫ R°) / ∋ A)° xs ys ↔ ∀ x, xs x → ∃ y, ys y ∧ R x y := Iff.rfl

/-- The pointwise readings of the three relations between subsets that `P(R)` and `E(R)` are
    built from, together. -/
public theorem powrel_readings {A B : RelSet.{0}} (R : A ⟶ B) (P : (pow A).carrier)
    (Q : (pow B).carrier) :
    (((∋ A ≫ R) / ∋ B) P Q ↔ ∀ w, Q w → ∃ s, P s ∧ R s w) ∧
    ((∋ B / (∋ A ≫ R))° P Q ↔ ∀ w, (∃ s, P s ∧ R s w) → Q w) ∧
    (((∋ B ≫ R°) / ∋ A)° P Q ↔ ∀ s, P s → ∃ w, Q w ∧ R s w) :=
  ⟨powrel_reading_reached R P Q, powrel_reading_closed R P Q, powrel_reading_reaches R P Q⟩

/-- `P(R)` read pointwise: every member of `ys` is reached from `xs`, and every member of `xs` reaches
    into `ys` — `(∋R)/∋` and `((∋R°)/∋)°` together. -/
public theorem powerRel_reading {A B : RelSet.{0}} (R : A ⟶ B) (xs : (pow A).carrier)
    (ys : (pow B).carrier) :
    powerRel R xs ys ↔ (∀ y, ys y → ∃ x, xs x ∧ R x y) ∧ (∀ x, xs x → ∃ y, ys y ∧ R x y) := by
  -- `powerRel`'s left-division half is `((∋R°)/∋)°` with each witness's two facts swapped.
  have swap : ((∋ A)° \ (R ≫ (∋ B)°)) xs ys ↔ ((∋ B ≫ R°) / ∋ A)° xs ys :=
    ⟨fun h x hs => (h x hs).imp fun _ ⟨hR, hQ⟩ => ⟨hQ, hR⟩,
     fun h x hs => (h x hs).imp fun _ ⟨hQ, hR⟩ => ⟨hR, hQ⟩⟩
  exact and_comm.trans (and_congr (powrel_reading_reached R xs ys)
    (swap.trans (powrel_reading_reaches R xs ys)))

/-- Pointwise form of `E T ≫ est R`: `w` is an `est R`-choice over the `T`-images of the members
    of `P` iff some member has `w` as a `T`-image and `w` `R`-dominates every such image. -/
public theorem existsImage_comp_est_apply {A B : RelSet.{0}} (T : A ⟶ B) (R : B ⟶ B)
    (P : (pow A).carrier) (w : B.carrier) :
    (existsImage T ≫ est R) P w
      ↔ (∃ s, P s ∧ T s w) ∧ ∀ z, (∃ s, P s ∧ T s z) → R w z := by
  constructor
  · rintro ⟨Q, hQ, hest⟩
    have hQeq : Q = fun v => ∃ s, P s ∧ T s v := (existsImage_apply T P Q).mp hQ
    subst hQeq
    exact (est_apply R _ w).mp hest
  · intro h
    exact ⟨_, (existsImage_apply T P _).mpr rfl, (est_apply R _ w).mpr h⟩

/-- **(7.9)**, `R` reflexive: `P(S) est(R) = (∋S)∩(∈\(SR°))`.  `⊑` is `powerRel_comp_est_le`; `⊒`
    needs the set `y` the right-hand side only describes, which the set model has: the `S`-images
    of `X` that `a` `R`-dominates, `a` among them because `R` is reflexive. -/
public theorem powerRel_comp_est {B A : RelSet.{0}} (S : B ⟶ A) (R : A ⟶ A) (hrefl : 𝟙 A ⊑ R) :
    powerRel S ≫ est R = (∋ B ≫ S) ∩ (((∋ B)°) \ (S ≫ R°)) := by
  refine le_antisymm (powerRel_comp_est_le S R) (le_iff.mpr ?_)
  rintro X a ⟨⟨b, hb, hSb⟩, hdiv⟩
  refine ⟨fun a' => (∃ b, X b ∧ S b a') ∧ R a a',
    ⟨fun b' hb' => ?_, fun a' ha' => ha'.1⟩, ⟨⟨b, hb, hSb⟩, le_iff.mp hrefl a a rfl⟩, fun _ hz => hz.2⟩
  obtain ⟨a', hS', hR'⟩ := hdiv b' hb'
  exact ⟨a', hS', ⟨b', hb', hS'⟩, hR'⟩

/-! ## Honest headline: a deterministic solver IS `Λspec ≫ est D`

  This is the bridge that lets an optimization case study state its headline as the actual
  morphism equation `solve = Λ spec ≫ est D` (§7.5's `max D · Λ spec`), instead of only in
  prose.  It consumes exactly the two halves the case study already proves — achievability
  (`hsound`) and domination (`hbest`) — plus antisymmetry of the preference order `D`, which
  pins the maximum uniquely so `solve` (a map) equals it. -/

/-- **Morphism-equation headline for a maximization solver.**  If `solveFn` always produces a
    `spec`-value (`hsound`) that `D`-dominates every `spec`-value (`hbest`), and the preference
    order `D` is antisymmetric, then `graph solveFn = Λ spec ≫ est D` — the program is exactly
    `max D · Λ spec` as a relation, not merely pointwise.  For a `≤`-maximum take `D w z := z ≤ w`;
    for a `≤`-minimum take `D w z := w ≤ z` (`est` of the reversed order). -/
public theorem eq_Λ_comp_est {d : RelSet.{0}} {V : Type} (D : (⟨V⟩ : RelSet.{0}) ⟶ ⟨V⟩)
    (hanti : ∀ x y : V, D x y → D y x → x = y)
    (solveFn : d.carrier → V) (spec : d ⟶ (⟨V⟩ : RelSet.{0}))
    (hsound : ∀ xs, spec xs (solveFn xs))
    (hbest : ∀ xs v, spec xs v → D (solveFn xs) v) :
    (graph solveFn : d ⟶ (⟨V⟩ : RelSet.{0})) = Λ spec ≫ est D := by
  apply hom_ext; intro xs w
  rw [comp_apply]
  constructor
  · intro hw
    have hwe : w = solveFn xs := hw
    subst hwe
    refine ⟨fun v => spec xs v, ?_, (est_apply D _ _).mpr ⟨hsound xs, hbest xs⟩⟩
    rw [Λ_eq_classifier]; rfl
  · rintro ⟨P, hAP, hmax⟩
    rw [Λ_eq_classifier] at hAP
    have hPeq : P = fun v => spec xs v := hAP
    subst hPeq
    obtain ⟨hmem, hdomw⟩ := (est_apply D _ _).mp hmax
    exact hanti w (solveFn xs) (hdomw (solveFn xs) (hsound xs)) (hbest xs w hmem)

/-! ## §7.2's instance: `+` distributes over `≤` -/

/-- Addition as an arrow `Nat×Nat ⟶ Nat` of `Rel(Set)`, the algebra of the relator `Δ`. -/
@[expose] public def plusRel : Alg Δ (⟨Nat⟩ : RelSet.{0}) :=
  -- `Nat.add`/`Nat.le` and not `+`/`≤`: the `binop%` elaborator reads the OPERANDS' types, and a
  -- component of the relator's object is one only up to unfolding, where the instance search stops.
  fun p n => Nat.add p.1 p.2 = n

/-- The order `≤` on `Nat` as an endorelation, the `R` of `est R`. -/
@[expose] public def leRel : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}) := fun x y => Nat.le x y

/-- `{x+y ∣ x ∈ xs ∧ y ∈ ys}` — the set the square's top edge carries `(xs,ys)` to.  Named rather
    than written out at the corner it labels: the picture sets a corner's value in one line. -/
@[expose] public def sums (xs ys : (pow (⟨Nat⟩ : RelSet.{0})).carrier) :
    (pow (⟨Nat⟩ : RelSet.{0})).carrier := fun n => ∃ x y, xs x ∧ ys y ∧ Nat.add x y = n

-- THE SET OF SUMS IS SPELLED AS THE SET IT IS: a name says what the point is called and the
-- set-builder says what is IN it.  A NOTATION, since no term prints its own brackets.
notation:max "{x+y∣x∈" xs "∧y∈" ys "}" => sums xs ys

/-- `min(xs)` — the least member of `xs`, the point `est(≤)` sends `xs` to; `xs` stays explicit
    because it is what the printed corner shows.  The witness is a binder, not `Classical.choose`:
    a set of naturals is `Nat → Prop`, nothing computes its least member, and the statement is about
    sets that have one. -/
@[expose] public def minOf (xs : (pow (⟨Nat⟩ : RelSet.{0})).carrier)
    (m : {a // est leRel xs a}) : Nat := m.val

-- `minOf xs m` is the note's `min(xs)`.  The witness `m` is not written, so the unexpander drops
-- it and the parser takes it as a hole; a notation cannot, since a notation supplies every argument.
syntax:max "min(" term ")" : term
macro_rules | `(min($xs)) => `(minOf $xs _)

open Lean PrettyPrinter in
@[app_unexpander minOf] public meta def unexpandMinOf : Unexpander
  | `($_ $xs $_m) => `(min($xs))
  | _ => throw ()

/-- **`+` distributes over `≤`** — `Distributes` (§7.2) at `Rel(Set)`'s `+` and `est(≤)`: the
    smallest sum of a member of `xs` and a member of `ys` is the sum of the smallest of each.

    The four points are the square's corners read at `(xs,ys)`: they say what the picture writes
    under each object, and they are hypotheses because the terms are of this statement's own
    context — `(xs,ys)` names binders of it — where an attribute is elaborated outside it. -/
public theorem plus_distributes_le
    {xs ys : (pow (⟨Nat⟩ : RelSet.{0})).carrier}
    (mx : {a // est leRel xs a}) (my : {a // est leRel ys a})
    {fea : (Δ.obj (pow (⟨Nat⟩ : RelSet.{0}))).carrier} (_hfea : fea = (xs, ys))
    {zs : (pow (⟨Nat⟩ : RelSet.{0})).carrier}
    (_hzs : zs = sums xs ys)
    {fa : (Δ.obj (⟨Nat⟩ : RelSet.{0})).carrier}
    (_hfa : fa = (minOf xs mx, minOf ys my))
    {c : Nat} (_hc : c = minOf xs mx + minOf ys my) :
    Distributes (F := Δ) plusRel leRel := by
  refine RelSet.le_iff.mpr ?_
  rintro p w ⟨q, hq, hw⟩
  obtain ⟨hq1, hq2⟩ := (delta_map_apply (est leRel) p q).mp hq
  obtain ⟨hm1, hd1⟩ := (est_apply leRel p.1 q.1).mp hq1
  obtain ⟨hm2, hd2⟩ := (est_apply leRel p.2 q.2).mp hq2
  refine (Λ_comp_est_apply _ leRel p w).mpr
    ⟨⟨q, (delta_map_apply (∋ (⟨Nat⟩ : RelSet.{0})) p q).mpr ⟨hm1, hm2⟩, hw⟩, ?_⟩
  rintro z ⟨r, hr, hz⟩
  obtain ⟨hr1, hr2⟩ := (delta_map_apply (∋ (⟨Nat⟩ : RelSet.{0})) p r).mp hr
  have hw' : Nat.add q.1 q.2 = w := hw
  have hz' : Nat.add r.1 r.2 = z := hz
  have h1 : Nat.le q.1 r.1 := hd1 r.1 hr1
  have h2 : Nat.le q.2 r.2 := hd2 r.2 hr2
  show Nat.le w z
  exact hw' ▸ hz' ▸ Nat.add_le_add h1 h2

/-! ## Monotonic algebras at points (B&dM p.172) -/

/-- **A bound over the image of `f` is a bound over `f`'s arguments**: `Q` holds at every `z = f(v)`
    with `P(v)` iff `P(v) ⟹ Q(f(v))`. -/
public theorem forall_image_imp_iff {α β : Type _} {P : α → Prop} {Q : β → Prop} {f : α → β} :
    (∀ z, (∃ v, P v ∧ z = f v) → Q z) ↔ ∀ v, P v → Q (f v) :=
  calc (∀ z, (∃ v, P v ∧ z = f v) → Q z)
      ↔ ∀ z v, P v ∧ z = f v → Q z := forall_congr' fun _ => exists_imp
    _ ↔ ∀ v z, P v ∧ z = f v → Q z := forall_comm
    _ ↔ ∀ v z, z = f v ∧ P v → Q z :=
      forall_congr' fun _ => forall_congr' fun _ => imp_congr_left and_comm
    _ ↔ ∀ v z, z = f v → P v → Q z := forall_congr' fun _ => forall_congr' fun _ => and_imp
    _ ↔ ∀ v, P v → Q (f v) := forall_congr' fun _ => forall_eq

/-- **`F(R)` at `F(X)=L+E×X`, case by case**: a statement over `F(R)`-related pairs is one over
    equal leaves and one over pairs with the same element and `R`-related tails. -/
public theorem CL.forall_Fmap_imp_iff {L E : Type} {C : RelSet.{0}} {R : C ⟶ C}
    {Q : L ⊕ (E × C.carrier) → L ⊕ (E × C.carrier) → Prop} :
    (∀ u v : L ⊕ (E × C.carrier), (CL.F L E).map R u v → Q u v) ↔
      (∀ l l', l = l' → Q (.inl l) (.inl l')) ∧
        ∀ e x e' y, e = e' ∧ R x y → Q (.inr (e, x)) (.inr (e', y)) :=
  calc (∀ u v : L ⊕ (E × C.carrier), (CL.F L E).map R u v → Q u v)
      ↔ (∀ l v, (CL.F L E).map R (.inl l) v → Q (.inl l) v) ∧
          ∀ p v, (CL.F L E).map R (.inr p) v → Q (.inr p) v := Sum.forall
    _ ↔ (∀ l, (∀ l', (CL.F L E).map R (.inl l) (.inl l') → Q (.inl l) (.inl l')) ∧
            ∀ q, (CL.F L E).map R (.inl l) (.inr q) → Q (.inl l) (.inr q)) ∧
          ∀ p, (∀ l', (CL.F L E).map R (.inr p) (.inl l') → Q (.inr p) (.inl l')) ∧
            ∀ q, (CL.F L E).map R (.inr p) (.inr q) → Q (.inr p) (.inr q) :=
      and_congr (forall_congr' fun _ => Sum.forall) (forall_congr' fun _ => Sum.forall)
    _ ↔ (∀ l l', l = l' → Q (.inl l) (.inl l')) ∧
          ∀ p q, (p.1 = q.1 ∧ R p.2 q.2) → Q (.inr p) (.inr q) :=
      and_congr (forall_congr' fun _ => and_iff_left fun _ h => (h : False).elim)
        (forall_congr' fun _ => and_iff_right fun _ h => (h : False).elim)
    _ ↔ (∀ l l', l = l' → Q (.inl l) (.inl l')) ∧
          ∀ e x q, (e = q.1 ∧ R x q.2) → Q (.inr (e, x)) (.inr q) := and_congr_right fun _ => Prod.forall
    _ ↔ (∀ l l', l = l' → Q (.inl l) (.inl l')) ∧
          ∀ e x e' y, e = e' ∧ R x y → Q (.inr (e, x)) (.inr (e', y)) :=
      and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => Prod.forall

/-- **A bound over the `f`-images of `P`-related pairs is a bound over `f` of the pairs** —
    `forall_image_imp_iff` once per end of the pair. -/
public theorem forall_image₂_imp_iff {α β : Type _} {P : α → α → Prop} {Q : β → β → Prop}
    {f : α → β} :
    (∀ x y, (∃ u, x = f u ∧ ∃ v, P u v ∧ y = f v) → Q x y) ↔ ∀ u v, P u v → Q (f u) (f v) :=
  calc (∀ x y, (∃ u, x = f u ∧ ∃ v, P u v ∧ y = f v) → Q x y)
      ↔ ∀ y x, (∃ u, x = f u ∧ ∃ v, P u v ∧ y = f v) → Q x y := forall_comm
    _ ↔ ∀ y x, (∃ u, (∃ v, P u v ∧ y = f v) ∧ x = f u) → Q x y :=
      forall_congr' fun _ => forall_congr' fun _ => imp_congr_left (exists_congr fun _ => and_comm)
    _ ↔ ∀ y u, (∃ v, P u v ∧ y = f v) → Q (f u) y :=
      forall_congr' fun y => forall_image_imp_iff (Q := fun x => Q x y)
    _ ↔ ∀ u y, (∃ v, P u v ∧ y = f v) → Q (f u) y := forall_comm
    _ ↔ ∀ u v, P u v → Q (f u) (f v) := forall_congr' fun _ => forall_image_imp_iff

/-- **`f°Rg` at points**: it relates `x` to `y` when `x = f(u)`, `u R v` and `y = g(v)`. -/
public theorem recip_graph_comp_graph_apply {A B C D : RelSet.{0}} (f : A.carrier → B.carrier)
    (R : A ⟶ C) (g : C.carrier → D.carrier) (x : B.carrier) (y : D.carrier) :
    ((graph f)° ≫ R ≫ graph g) x y ↔ ∃ u, x = f u ∧ ∃ v, R u v ∧ y = g v :=
  calc ((graph f)° ≫ R ≫ graph g) x y
      ↔ ∃ u, (graph f)° x u ∧ (R ≫ graph g) u y := iff_of_eq (comp_apply _ _ x y)
    _ ↔ ∃ u, x = f u ∧ (R ≫ graph g) u y :=
      exists_congr fun u => and_congr_left fun _ =>
        iff_of_eq ((recip_apply (graph f) x u).trans (graph_apply f u x))
    _ ↔ ∃ u, x = f u ∧ ∃ v, R u v ∧ graph g v y :=
      exists_congr fun u => and_congr_right fun _ => iff_of_eq (comp_apply R (graph g) u y)
    _ ↔ ∃ u, x = f u ∧ ∃ v, R u v ∧ y = g v :=
      exists_congr fun _ => and_congr_right fun _ => exists_congr fun v =>
        and_congr_right fun _ => iff_of_eq (graph_apply g v y)

/-- **Shunting the map `f` at `≤`**: `F(≤)f⊑f≤` iff `f°F(≤)f⊑≤` — `map_shunt_left` at `R:=F(≤)f`. -/
public theorem graph_pres_iff_conj {F : Relator RelSet.{0} RelSet.{0}} {A : RelSet.{0}}
    (f : (F.obj A).carrier → A.carrier) («≤» : A ⟶ A) :
    F.map «≤» ≫ graph f ⊑ graph f ≫ «≤» ↔ (graph f)° ≫ F.map «≤» ≫ graph f ⊑ «≤» :=
  calc F.map «≤» ≫ graph f ⊑ graph f ≫ «≤»
      ↔ (graph f)° ≫ F.map «≤» ≫ graph f ⊑ «≤» := (map_shunt_left (graph_map f) _ «≤»).symm

calc_steps graph_pres_iff_conj

/-- **`f°F(≤)f⊑≤` at points**: `F(≤)`-related arguments go to `≤`-related results. -/
public theorem graph_conj_le_iff_monotone {F : Relator RelSet.{0} RelSet.{0}} {A : RelSet.{0}}
    (f : (F.obj A).carrier → A.carrier) («≤» : A ⟶ A) :
    (graph f)° ≫ F.map «≤» ≫ graph f ⊑ «≤» ↔ ∀ u v, F.map «≤» u v → «≤» (f u) (f v) :=
  calc (graph f)° ≫ F.map «≤» ≫ graph f ⊑ «≤»
      ↔ ∀ x y, ((graph f)° ≫ F.map «≤» ≫ graph f) x y → «≤» x y := le_iff
    _ ↔ ∀ x y, (∃ u, x = f u ∧ ∃ v, F.map «≤» u v ∧ y = f v) → «≤» x y :=
      forall_congr' fun x => forall_congr' fun y =>
        imp_congr_left (recip_graph_comp_graph_apply f (F.map «≤») f x y)
    _ ↔ ∀ u v, F.map «≤» u v → «≤» (f u) (f v) := forall_image₂_imp_iff

/-- **A map `f` is monotonic on `≤` iff `F(≤)`-related arguments go to `≤`-related results** —
    the shunting step, then its reading at points. -/
public theorem graph_pres_iff_monotone {F : Relator RelSet.{0} RelSet.{0}} {A : RelSet.{0}}
    (f : (F.obj A).carrier → A.carrier) («≤» : A ⟶ A) :
    Pres (F := F) (graph f) «≤» ↔ ∀ u v, F.map «≤» u v → «≤» (f u) (f v) :=
  calc Pres (F := F) (graph f) «≤»
      ↔ (graph f)° ≫ F.map «≤» ≫ graph f ⊑ «≤» := graph_pres_iff_conj f «≤»
    _ ↔ ∀ u v, F.map «≤» u v → «≤» (f u) (f v) := graph_conj_le_iff_monotone f «≤»

/-- **At `F(X)=L+E×X`, monotonic on a reflexive `≤` means monotone in the tail, `e` held still** —
    `F(≤)` relates a leaf only to itself and a pair only to one with the same element. -/
public theorem CL.graph_pres_iff_monotone_tail {L E : Type} {A : RelSet.{0}}
    (f : L ⊕ (E × A.carrier) → A.carrier) {«≤» : A ⟶ A} (hrefl : 𝟙 A ⊑ «≤») :
    Pres (F := CL.F L E) (graph f) «≤» ↔
      ∀ e x y, «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e, y))) :=
  calc Pres (F := CL.F L E) (graph f) «≤»
      ↔ ∀ u v, (CL.F L E).map «≤» u v → «≤» (f u) (f v) :=
        graph_pres_iff_monotone (F := CL.F L E) f «≤»
    _ ↔ (∀ l l', l = l' → «≤» (f (.inl l)) (f (.inl l'))) ∧
          ∀ e x e' y, e = e' ∧ «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e', y))) :=
      CL.forall_Fmap_imp_iff (Q := fun u v => «≤» (f u) (f v))
    _ ↔ (∀ l, «≤» (f (.inl l)) (f (.inl l))) ∧
          ∀ e x e' y, e = e' ∧ «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e', y))) :=
      and_congr_left fun _ => forall_congr' fun _ => forall_eq'
    _ ↔ (∀ l, «≤» (f (.inl l)) (f (.inl l))) ∧
          ∀ e x y e', e = e' ∧ «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e', y))) :=
      and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_comm
    _ ↔ (∀ l, «≤» (f (.inl l)) (f (.inl l))) ∧
          ∀ e x y e', e = e' → «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e', y))) :=
      and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => and_imp
    _ ↔ (∀ l, «≤» (f (.inl l)) (f (.inl l))) ∧
          ∀ e x y, «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e, y))) :=
      and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_eq'
    _ ↔ ∀ e x y, «≤» x y → «≤» (f (.inr (e, x))) (f (.inr (e, y))) :=
      and_iff_right fun _ => le_iff.mp hrefl _ _ ((id_apply _ _).mpr rfl)

/-! ## Down-sets under `(≥)`: the laws behind a running maximum -/

/-- `min : ℕ×ℕ ⟶ ℕ`. -/
@[expose] public def minR : (⟨Nat × Nat⟩ : RelSet.{0}) ⟶ ⟨Nat⟩ := graph fun p => min p.1 p.2

/-- `Λ(S) est(≥) = f` when `f(a)` is the greatest `S`-image of `a`. -/
public theorem Λ_est_greatest {A : RelSet.{0}} (S : A ⟶ ⟨Nat⟩) (f : A.carrier → Nat)
    (h : ∀ a, S a (f a) ∧ ∀ z, S a z → z ≤ f a) : Λ S ≫ est (· ≥ ·) = graph f :=
  hom_ext fun a m => (Λ_comp_est_apply S (· ≥ ·) a m).trans
    ⟨fun ⟨hm, hmax⟩ => Nat.le_antisymm ((h a).2 m hm) (hmax _ (h a).1), fun e => by subst e; exact h a⟩

/-- `S(≥) = Λ(S) est(≥) (≥)` when every `S`-fibre has a greatest element: below some image is below the greatest. -/
public theorem down_est {A : RelSet.{0}} (S : A ⟶ ⟨Nat⟩) (f : A.carrier → Nat)
    (h : ∀ a, S a (f a) ∧ ∀ z, S a z → z ≤ f a) : S ≫ (· ≥ ·) = (Λ S ≫ est (· ≥ ·)) ≫ (· ≥ ·) := by
  rw [Λ_est_greatest S f h]
  exact hom_ext fun a k => ⟨fun ⟨v, hv, hk⟩ => ⟨f a, rfl, Nat.le_trans hk ((h a).2 v hv)⟩,
    fun ⟨_, e, hk⟩ => ⟨f a, (h a).1, by subst e; exact hk⟩⟩

/-- `X(≥) ∩ Y(≥) = ⟪X,Y⟫ min (≥)`: below an image of each is below their minimum. -/
public theorem down_inter {A : RelSet.{0}} (X Y : A ⟶ ⟨Nat⟩) :
    (X ≫ (· ≥ ·)) ∩ (Y ≫ (· ≥ ·)) = ⟪X, Y⟫ ≫ minR ≫ (· ≥ ·) :=
  hom_ext fun _ k => ⟨fun ⟨⟨x, hx, hkx⟩, ⟨y, hy, hky⟩⟩ => ⟨(x, y), ⟨hx, hy⟩, _, rfl, Nat.le_min.mpr ⟨hkx, hky⟩⟩,
    fun ⟨⟨x, y⟩, ⟨hx, hy⟩, _, e, hk⟩ => by
      subst e; exact ⟨⟨x, hx, (Nat.le_min.mp hk).1⟩, ⟨y, hy, (Nat.le_min.mp hk).2⟩⟩⟩

/-- `Λ(X(≥)) est(≥) = X` for simple `X`: the greatest point below `X(a)` is `X(a)`. -/
public theorem est_down {A : RelSet.{0}} (X : A ⟶ ⟨Nat⟩) (hX : Simple X) : Λ (X ≫ (· ≥ ·)) ≫ est (· ≥ ·) = X := by
  have hs : ∀ a y y', X a y → X a y' → y = y' := fun a y y' hy hy' =>
    le_iff.mp (show X° ≫ X ⊑ 𝟙 _ from hX) y y' ⟨a, hy, hy'⟩
  exact hom_ext fun a m => (Λ_comp_est_apply _ ((· ≥ ·) : (⟨Nat⟩ : RelSet.{0}) ⟶ ⟨Nat⟩) a m).trans
    ⟨fun ⟨⟨x, hx, hmx⟩, hmax⟩ => by rw [Nat.le_antisymm hmx (hmax x ⟨x, hx, Nat.le_refl x⟩)]; exact hx,
     fun hm => ⟨⟨m, hm, Nat.le_refl m⟩, fun z ⟨x, hx, hz⟩ => by rw [← hs a x m hx hm]; exact hz⟩⟩

/-! ## `|W|`: the number of pairs of a finite relation into `ℕ` -/

/-- `|W| ≜ Σ_{a∈as} #{k<b ∣ W(a,k)}`: the pairs of `W`, over an enumeration `as` of its source and a bound `b`
    on its target. -/
@[expose] public def card {A : RelSet.{0}} (as : List A.carrier) (b : Nat) (W : A ⟶ ⟨Nat⟩)
    [∀ a k, Decidable (W a k)] : Nat :=
  (as.map fun a => ((List.range b).filter fun k => decide (W a k)).length).sum

/-- `#{k<b ∣ lo<k≤hi} = min(b,hi+1) − min(b,lo+1)`. -/
public theorem count_interval (p : Nat → Prop) [DecidablePred p] (lo hi : Nat) (hp : ∀ k, p k ↔ lo < k ∧ k ≤ hi) :
    ∀ b, ((List.range b).filter fun k => decide (p k)).length = min b (hi + 1) - min b (lo + 1)
  | 0 => by simp
  | b + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_interval p lo hi hp b]
    by_cases h : p b
    · have := (hp b).mp h; simp [h]; omega
    · -- split the negated conjunction by hand: `omega` reads `¬(A ∧ B)` classically
      have hn : ¬(lo < b ∧ b ≤ hi) := mt (hp b).mpr h
      simp [h]
      by_cases hl : lo < b
      · have : hi < b := Nat.lt_of_not_le fun hb => hn ⟨hl, hb⟩
        omega
      · omega

/-- `|W| = Σ_{a∈as} (hi(a)−lo(a))` when each fibre of `W` is the interval `(lo(a), hi(a)]` below the bound. -/
public theorem card_intervals {A : RelSet.{0}} (as : List A.carrier) (b : Nat) (W : A ⟶ ⟨Nat⟩)
    [∀ a k, Decidable (W a k)] (lo hi : A.carrier → Nat) (hW : ∀ a k, W a k ↔ lo a < k ∧ k ≤ hi a)
    (hb : ∀ a, hi a < b) : card as b W = (as.map fun a => hi a - lo a).sum := by
  unfold card
  congr 1; apply List.map_congr_left; intro a _
  exact (count_interval (fun k => W a k) (lo a) (hi a) (hW a) b).trans (by have := hb a; omega)

/-! ## A relational fold on `Nat` -/

/-- **`⦇[zero, succ ∪ 𝟙]⦈ = ≥`**: `n` is folded to every `m ≤ n` (`⦇R⦈(1) = {1,0}`), since each
    step either counts one more or stays; `≥` is the converse `leRel°` of the order `≤`. -/
public theorem geq_cata :
    (leRel° : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Nat⟩ : RelSet.{0})) Nat.zero (Nat.succ ∪ 𝟙 (⟨Nat⟩ : RelSet.{0}))
            : Alg natF (⟨Nat⟩ : RelSet.{0}))⦈ := by
  rw [zero_eq, succ_eq]
  refine (relCata_UP natInitial _ _).mp ?_
  apply hom_ext; intro u r
  cases u with
  | inl d =>
    cases d
    constructor
    · rintro ⟨n, rfl, h⟩
      exact ⟨Sum.inl (), (natF_map_inl _ _).mpr rfl,
        (ListRel.junc_sum_inl _ _ _ _).mpr (Nat.le_zero.mp h)⟩
    · rintro ⟨v, hv, h⟩
      rw [natF_map_inl] at hv; subst hv
      have h1 := (ListRel.junc_sum_inl _ _ _ _).mp h
      exact ⟨_, rfl, Nat.le_zero.mpr h1⟩
  | inr p =>
    constructor
    · rintro ⟨n, rfl, h⟩
      rcases Nat.le_succ_iff.mp h with hr | hr
      · exact ⟨Sum.inr r, (natF_map_inr _ _ _).mpr ⟨r, hr, rfl⟩,
          (ListRel.junc_sum_inr _ _ _ _).mpr (Or.inr rfl)⟩
      · exact ⟨Sum.inr p, (natF_map_inr _ _ _).mpr ⟨_, Nat.le_refl _, rfl⟩,
          (ListRel.junc_sum_inr _ _ _ _).mpr (Or.inl hr)⟩
    · rintro ⟨v, hv, h⟩
      obtain ⟨b, hb, rfl⟩ := (natF_map_inr _ _ _).mp hv
      have h1 := (ListRel.junc_sum_inr _ _ _ _).mp h
      rcases h1 with h2 | h2
      · exact ⟨_, rfl, Nat.le_trans (Nat.le_of_eq h2) (Nat.succ_le_succ hb)⟩
      · exact ⟨_, rfl, Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.le_succ_of_le hb)⟩

end Freyd.Alg.RelSet
