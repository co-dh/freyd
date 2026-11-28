/-
  Bird & de Moor's LEAF-LABELLED binary tree `tree A ::= tip A ∣ bin (tree A, tree A)` as an
  initial algebra in `Rel(Set)` — the datatype §9.3's optimal-bracketing problem is stated over.

  `F X = A + X²`, so `F(R) = 𝟙 + R²`: the labels sit at the LEAVES, and a node carries nothing
  but its two subtrees.  That is a different functor from `AOP.A6_TreeBin`'s
  `F X = 1 + (X × A × X)` (labels at the internal nodes, empty leaves), so the two datatypes are
  siblings, not variants of one another.  Section-for-section port of `AOP.A6_TreeBin`: the
  functor as a `Relator` (with `PreservesRecip`), the structural fold defined DIRECTLY from the
  algebra-relation (no choice), the `InitialAlgebra` package, and reflection `⦇[tip,bin]⦈ = 𝟙`.
  Mathlib-free.
-/
module

-- The junction's two injection laws (`ListRel.junc_sum_inl`/`_inr`) are stated once, over any
-- `sumCop`, and the slide `F(X)[tip,bin] = [tip,(X×X)bin]` below is proved from them.
public import AOP.A6_1_RelSet
public import Freyd.RelSet
public import AOP.A5_6_ListCombinators

set_option linter.unusedVariables false

namespace Freyd.Alg.RelSet.TT

open Freyd

variable {A : Type}

/-- **mct-defn**: `tree A::=tip A∣bin (tree A,tree A)`. -/
public inductive Tree (A : Type) where
  | tip : A → Tree A
  | bin : Tree A → Tree A → Tree A

/-- The number of tips. -/
@[expose] public def Tree.size : Tree A → Nat
  | Tree.tip _ => 1
  | Tree.bin l r => l.size + r.size

/-- The object carrying `Tree A`. -/
@[expose] public abbrev dTree (A : Type) : RelSet.{0} := ⟨Tree A⟩
/-- The object carrying the label type `A`. -/
@[expose] public abbrev dA (A : Type) : RelSet.{0} := ⟨A⟩

/-! ## The functor `F X = A + X²` -/

/-- Carrier of `F X`. -/
@[expose] public def TFobj (A : Type) (C : RelSet.{0}) : RelSet.{0} :=
  ⟨A ⊕ (C.carrier × C.carrier)⟩

/-- **mct-defn**: `F(R)=𝟙+R²` — the identity on the label summand, `R` in both slots of a node. -/
@[expose] public def Fmap (A : Type) {C c' : RelSet.{0}} (R : C ⟶ c') : TFobj A C ⟶ TFobj A c' :=
  fun u v => match u, v with
    | Sum.inl a, Sum.inl a' => a = a'
    | Sum.inr p, Sum.inr q => R p.1 q.1 ∧ R p.2 q.2
    | _, _ => False

@[simp] public theorem Fmap_ll (A : Type) {C c' : RelSet.{0}} (R : C ⟶ c') (a a' : A) :
    Fmap A R (Sum.inl a) (Sum.inl a') = (a = a') := rfl
@[simp] public theorem Fmap_rr (A : Type) {C c' : RelSet.{0}} (R : C ⟶ c')
    (p : C.carrier × C.carrier) (q : c'.carrier × c'.carrier) :
    Fmap A R (Sum.inr p) (Sum.inr q) = (R p.1 q.1 ∧ R p.2 q.2) := rfl
@[simp] public theorem Fmap_lr (A : Type) {C c' : RelSet.{0}} (R : C ⟶ c') (a : A)
    (q : c'.carrier × c'.carrier) : Fmap A R (Sum.inl a) (Sum.inr q) = False := rfl
@[simp] public theorem Fmap_rl (A : Type) {C c' : RelSet.{0}} (R : C ⟶ c')
    (p : C.carrier × C.carrier) (a : A) : Fmap A R (Sum.inr p) (Sum.inl a) = False := rfl

/-- `F` is a relator (monotone functor) on `Rel(Set)`. -/
@[expose] public def F (A : Type) : Relator RelSet.{0} RelSet.{0} where
  obj := TFobj A
  map R := Fmap A R
  -- constructive (no `grind`): `grind` drags in Classical.choice, which would taint every
  -- catamorphism over `F` (the repo bar is axioms ⊆ {propext, Quot.sound})
  map_id C := hom_ext fun u v => by
    cases u <;> cases v
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · next a q => exact ⟨False.elim, fun h => nomatch (show Sum.inl a = Sum.inr q from h)⟩
    · next p a => exact ⟨False.elim, fun h => nomatch (show Sum.inr p = Sum.inl a from h)⟩
    · next p q =>
      exact ⟨fun ⟨h1, h2⟩ => congrArg Sum.inr (Prod.ext h1 h2),
        fun h => by cases Sum.inr.inj h; exact ⟨rfl, rfl⟩⟩
  map_comp R S := hom_ext fun u v => by
    cases u with
    | inl a => cases v with
      | inl a' =>
        simp only [Fmap_ll, comp_apply]
        exact ⟨fun h => ⟨Sum.inl a, rfl, h⟩,
          fun ⟨w, hw1, hw2⟩ => by cases w with
            | inl m => exact hw1.trans hw2
            | inr q => exact hw1.elim⟩
      | inr q =>
        simp only [Fmap_lr, comp_apply]
        exact ⟨fun h => h.elim,
          fun ⟨w, hw1, hw2⟩ => by cases w with
            | inl m => exact hw2.elim
            | inr q' => exact hw1.elim⟩
    | inr p => cases v with
      | inl a' =>
        simp only [Fmap_rl, comp_apply]
        exact ⟨fun h => h.elim,
          fun ⟨w, hw1, hw2⟩ => by cases w with
            | inl m => exact hw1.elim
            | inr q' => exact hw2.elim⟩
      | inr q =>
        obtain ⟨pl, pr⟩ := p; obtain ⟨ql, qr⟩ := q
        simp only [Fmap_rr, comp_apply]
        constructor
        · rintro ⟨⟨m1, hRm1, hSm1⟩, ⟨m2, hRm2, hSm2⟩⟩
          exact ⟨Sum.inr (m1, m2), ⟨hRm1, hRm2⟩, ⟨hSm1, hSm2⟩⟩
        · rintro ⟨w, hw1, hw2⟩
          cases w with
          | inl m => rw [Fmap_rl] at hw1; exact hw1.elim
          | inr md =>
            obtain ⟨m1, m2⟩ := md
            rw [Fmap_rr] at hw1 hw2
            exact ⟨⟨m1, hw1.1, hw2.1⟩, ⟨m2, hw1.2, hw2.2⟩⟩
  map_mono {C c' R S} h := le_iff.mpr fun u v => by
    cases u <;> cases v <;> simp only [Fmap_ll, Fmap_rr, Fmap_lr, Fmap_rl] <;>
      first
        | exact id
        | exact fun hh => ⟨le_iff.mp h _ _ hh.1, le_iff.mp h _ _ hh.2⟩
        | exact False.elim

/-- `F` preserves converse. -/
public theorem F_preservesRecip (A : Type) : (F A).PreservesRecip := by
  intro C c' R
  apply hom_ext; intro u v
  cases u <;> cases v <;> simp only [F, Fmap_ll, Fmap_rr, Fmap_lr, Fmap_rl] <;>
    first
      | exact ⟨fun h => h.symm, fun h => h.symm⟩
      | exact Iff.rfl

/-! ## `Tree A` is the initial algebra of `F` -/

/-- **mct-defn**: the constructor map `h ≜ [tip,bin] : F (tree A) → tree A`. -/
@[expose] public def con : (TFobj A (dTree A)).carrier → Tree A
  | Sum.inl a => Tree.tip a
  | Sum.inr (l, r) => Tree.bin l r

/-- The relator SLIDES INTO ANY BRACKET: `F(X)[Z,W] = [Z,(X×X)W]` — the label arm is untouched,
    the node arm takes `X` in both slots. -/
public theorem Fmap_comp_junc {b c C : RelSet.{0}} (X : b ⟶ c) (Z : dA A ⟶ C)
    (W : (⟨c.carrier × c.carrier⟩ : RelSet.{0}) ⟶ C) :
    (F A).map X ≫ junc (sumCop (dA A) (⟨c.carrier × c.carrier⟩ : RelSet.{0})) Z W
      = junc (sumCop (dA A) (⟨b.carrier × b.carrier⟩ : RelSet.{0})) Z (rprodMap X X ≫ W) := by
  apply hom_ext; intro u y
  cases u with
  | inl a =>
    rw [ListRel.junc_sum_inl]
    constructor
    · rintro ⟨w, hw, hc⟩
      cases w with
      | inl a' => have h : a = a' := hw; subst h; exact (ListRel.junc_sum_inl _ _ _ _).mp hc
      | inr q => exact (hw : False).elim
    · intro h; exact ⟨Sum.inl a, rfl, (ListRel.junc_sum_inl _ _ _ _).mpr h⟩
  | inr p =>
    rw [ListRel.junc_sum_inr]
    constructor
    · rintro ⟨w, hw, hc⟩
      cases w with
      | inl a' => exact (hw : False).elim
      | inr q => exact ⟨q, hw, (ListRel.junc_sum_inr _ _ _ _).mp hc⟩
    · rintro ⟨q, hq, hb⟩; exact ⟨Sum.inr q, hq, (ListRel.junc_sum_inr _ _ _ _).mpr hb⟩

/-- **mct-defn**: `h≜[tip,bin]` — the constructor map IS the junction of the two constructors. -/
public theorem con_eq_junc :
    graph (con (A := A))
      = junc (sumCop (dA A) (⟨Tree A × Tree A⟩ : RelSet.{0})) (graph (Tree.tip (A := A)))
          (graph (fun p : Tree A × Tree A => Tree.bin p.1 p.2)) := by
  apply hom_ext; intro u y
  cases u with
  | inl a => rw [ListRel.junc_sum_inl]; exact Iff.rfl
  | inr p => obtain ⟨l, r⟩ := p; rw [ListRel.junc_sum_inr]; exact Iff.rfl

/-- **mct-defn**, the relator SLIDES INTO THE BRACKET: `F(X)[tip,bin] = [tip,(X×X)bin]` — one tape
    whose second arm carries the `X` in both slots, never a box `F(X)` in front of the junction. -/
public theorem Fmap_comp_con {b : RelSet.{0}} (X : b ⟶ dTree A) :
    (F A).map X ≫ graph (con (A := A))
      = junc (sumCop (dA A) (⟨b.carrier × b.carrier⟩ : RelSet.{0}))
          (graph (Tree.tip (A := A)))
          (rprodMap X X ≫ graph (fun p : Tree A × Tree A => Tree.bin p.1 p.2)) := by
  rw [con_eq_junc, Fmap_comp_junc]

/-- The structural fold, defined DIRECTLY from the algebra-relation `f` (no choice). -/
@[expose] public def cataTreeFold {C : RelSet.{0}} (f : TFobj A C ⟶ C) : Tree A → C.carrier → Prop
  | Tree.tip a => fun r => f (Sum.inl a) r
  | Tree.bin l r => fun res =>
      ∃ rl rr, cataTreeFold f l rl ∧ cataTreeFold f r rr ∧ f (Sum.inr (rl, rr)) res

@[simp] public theorem cataTreeFold_tip {C : RelSet.{0}} (f : TFobj A C ⟶ C) (a : A)
    (r : C.carrier) : cataTreeFold f (Tree.tip a) r = f (Sum.inl a) r := rfl
@[simp] public theorem cataTreeFold_bin {C : RelSet.{0}} (f : TFobj A C ⟶ C) (l r : Tree A)
    (res : C.carrier) : cataTreeFold f (Tree.bin l r) res =
      ∃ rl rr, cataTreeFold f l rl ∧ cataTreeFold f r rr ∧ f (Sum.inr (rl, rr)) res := rfl

public theorem cataTree_total {C : RelSet.{0}} (f : TFobj A C ⟶ C) (hf : Map f) :
    ∀ t : Tree A, ∃ r, cataTreeFold f t r
  | Tree.tip a => entire_total hf.1 (Sum.inl a)
  | Tree.bin l r => by
    obtain ⟨rl, hrl⟩ := cataTree_total f hf l
    obtain ⟨rr, hrr⟩ := cataTree_total f hf r
    obtain ⟨res, hres⟩ := entire_total hf.1 (Sum.inr (rl, rr))
    exact ⟨res, rl, rr, hrl, hrr, hres⟩

public theorem cataTree_functional {C : RelSet.{0}} (f : TFobj A C ⟶ C) (hf : Map f) :
    ∀ (t : Tree A) (r r' : C.carrier), cataTreeFold f t r → cataTreeFold f t r' → r = r'
  | Tree.tip a, r, r', h1, h2 => simple_uniq hf.2 h1 h2
  | Tree.bin l r, res, res', h1, h2 => by
    obtain ⟨rl, rr, hl, hr, hf1⟩ := h1
    obtain ⟨rl', rr', hl', hr', hf2⟩ := h2
    obtain rfl : rl = rl' := cataTree_functional f hf l rl rl' hl hl'
    obtain rfl : rr = rr' := cataTree_functional f hf r rr rr' hr hr'
    exact simple_uniq hf.2 hf1 hf2

public theorem cataTree_map {C : RelSet.{0}} (f : TFobj A C ⟶ C) (hf : Map f) :
    Map (a := dTree A) (b := C) (cataTreeFold f) := by
  refine ⟨?_, ?_⟩
  · show dom (cataTreeFold f) = Cat.id (dTree A)
    apply hom_ext; intro t t'
    refine ⟨fun h => h.1, fun (h : t = t') => ⟨h, ?_⟩⟩
    subst h
    obtain ⟨r, hr⟩ := cataTree_total f hf t
    exact ⟨r, hr, hr⟩
  · refine le_iff.mpr fun r r' h => ?_
    obtain ⟨t, h1, h2⟩ := h
    exact cataTree_functional f hf t r r' h1 h2

/-- The initial `F`-algebra structure on `Tree A`. -/
@[expose, instance] public def initial (A : Type) : InitialAlgebra (F A) where
  t := dTree A
  α := graph con
  α_map := graph_map con
  cata f _ := cataTreeFold f
  cata_map f hf := cataTree_map f hf
  cata_comm f hf := by
    apply hom_ext; intro u r
    cases u with
    | inl a =>
      constructor
      · intro h; obtain ⟨t, ht, hfold⟩ := h
        obtain rfl : t = Tree.tip a := ht
        exact ⟨Sum.inl a, rfl, hfold⟩
      · intro h; obtain ⟨v, hv, hfv⟩ := h
        cases v with
        | inl a' => obtain rfl : a = a' := hv; exact ⟨Tree.tip a, rfl, hfv⟩
        | inr q => exact hv.elim
    | inr p =>
      obtain ⟨pl, pr⟩ := p
      constructor
      · intro h; obtain ⟨t, ht, hfold⟩ := h
        obtain rfl : t = Tree.bin pl pr := ht
        obtain ⟨rl, rr, hl, hr, hfr⟩ := hfold
        exact ⟨Sum.inr (rl, rr), ⟨hl, hr⟩, hfr⟩
      · intro h; obtain ⟨v, hv, hfv⟩ := h
        cases v with
        | inl a => exact hv.elim
        | inr q =>
          obtain ⟨ql, qr⟩ := q
          exact ⟨Tree.bin pl pr, rfl, ql, qr, hv.1, hv.2, hfv⟩
  cata_unique f hf h hmap hcomm := by
    apply hom_ext; intro t
    induction t with
    | tip a =>
      intro r
      have key := congrFun (congrFun hcomm (Sum.inl a)) r
      constructor
      · intro hh
        have hlhs : (graph con ≫ h) (Sum.inl a) r := ⟨Tree.tip a, rfl, hh⟩
        rw [key] at hlhs
        obtain ⟨v, hv, hfv⟩ := hlhs
        cases v with
        | inl a' => obtain rfl : a = a' := hv; exact hfv
        | inr q => exact hv.elim
      · intro hc
        have hrhs : ((F A).map h ≫ f) (Sum.inl a) r := ⟨Sum.inl a, rfl, hc⟩
        rw [← key] at hrhs
        obtain ⟨t, ht, hh⟩ := hrhs
        obtain rfl : t = Tree.tip a := ht
        exact hh
    | bin l r ihl ihr =>
      intro res
      have key := congrFun (congrFun hcomm (Sum.inr (l, r))) res
      constructor
      · intro hh
        have hlhs : (graph con ≫ h) (Sum.inr (l, r)) res := ⟨Tree.bin l r, rfl, hh⟩
        rw [key] at hlhs
        obtain ⟨v, hv, hfv⟩ := hlhs
        cases v with
        | inl a => exact hv.elim
        | inr q =>
          obtain ⟨ql, qr⟩ := q
          exact ⟨ql, qr, (ihl ql).mp hv.1, (ihr qr).mp hv.2, hfv⟩
      · intro hc
        obtain ⟨rl, rr, hrl, hrr, hfr⟩ := hc
        have hrhs : ((F A).map h ≫ f) (Sum.inr (l, r)) res :=
          ⟨Sum.inr (rl, rr), ⟨(ihl rl).mpr hrl, (ihr rr).mpr hrr⟩, hfr⟩
        rw [← key] at hrhs
        obtain ⟨t, ht, hh⟩ := hrhs
        obtain rfl : t = Tree.bin l r := ht
        exact hh

/-- The catamorphism (fold) of `φ` as a genuine morphism `dTree A ⟶ c`. -/
@[expose] public def cataR {C : RelSet.{0}} (φ : TFobj A C ⟶ C) : dTree A ⟶ C := cataTreeFold φ

/-- The catamorphism computation rule for ANY algebra-relation `φ` (not just maps). -/
public theorem cataTreeFold_comm {C : RelSet.{0}} (φ : TFobj A C ⟶ C) :
    graph con ≫ cataTreeFold φ = (F A).map (cataTreeFold φ) ≫ φ := by
  apply hom_ext; intro u r
  cases u with
  | inl a =>
    constructor
    · intro h; obtain ⟨t, ht, hfold⟩ := h
      obtain rfl : t = Tree.tip a := ht
      exact ⟨Sum.inl a, rfl, hfold⟩
    · intro h; obtain ⟨v, hv, hfv⟩ := h
      cases v with
      | inl a' => obtain rfl : a = a' := hv; exact ⟨Tree.tip a, rfl, hfv⟩
      | inr q => exact hv.elim
  | inr p =>
    obtain ⟨pl, pr⟩ := p
    constructor
    · intro h; obtain ⟨t, ht, hfold⟩ := h
      obtain rfl : t = Tree.bin pl pr := ht
      obtain ⟨rl, rr, hl, hr, hfr⟩ := hfold
      exact ⟨Sum.inr (rl, rr), ⟨hl, hr⟩, hfr⟩
    · intro h; obtain ⟨v, hv, hfv⟩ := h
      cases v with
      | inl a => exact hv.elim
      | inr q =>
        obtain ⟨ql, qr⟩ := q
        exact ⟨Tree.bin pl pr, rfl, ql, qr, hv.1, hv.2, hfv⟩

/-- The structural tree fold IS the relational catamorphism `relCata I φ` (Eilenberg–Wright). -/
public theorem cataR_eq_relCata {C : RelSet.{0}} (φ : Alg (F A) C) :
    cataR φ = relCata φ :=
  (relCata_UP (initial A) φ (cataR φ)).mp (cataTreeFold_comm φ)

/-- **`size = ⦇[one, plus]⦈`** (B&dM §2.6): fold the tip tree, each tip contributing `one` and each
    `bin` adding the two subtree counts by `plus`. -/
public theorem size_cata :
    (graph (Tree.size (A := A)) : dTree A ⟶ (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (sumCop (dA A) ⟨Nat × Nat⟩) (graph fun _ : A => 1) ListRel.plus
            : Alg (F A) (⟨Nat⟩ : RelSet.{0}))⦈ := by
  refine (relCata_UP (initial A) _ _).mp (hom_ext fun u r => ?_)
  cases u with
  | inl a =>
    constructor
    · rintro ⟨t, ht, hr⟩
      obtain rfl : t = Tree.tip a := ht
      exact ⟨Sum.inl a, rfl, (ListRel.junc_sum_inl _ _ _ _).mpr hr⟩
    · rintro ⟨v, hv, hfv⟩
      cases v with
      | inl a' => obtain rfl : a = a' := hv; exact ⟨Tree.tip a, rfl, (ListRel.junc_sum_inl (graph fun _ : A => (1 : Nat)) ListRel.plus a r).mp hfv⟩
      | inr q => exact hv.elim
  | inr p =>
    obtain ⟨pl, pr⟩ := p
    constructor
    · rintro ⟨t, ht, hr⟩
      obtain rfl : t = Tree.bin pl pr := ht
      exact ⟨Sum.inr (pl.size, pr.size), ⟨rfl, rfl⟩, (ListRel.junc_sum_inr _ _ _ _).mpr hr⟩
    · rintro ⟨v, hv, hfv⟩
      cases v with
      | inl a => exact hv.elim
      | inr q =>
        obtain ⟨ql, qr⟩ := q
        obtain ⟨rfl, rfl⟩ : ql = pl.size ∧ qr = pr.size := hv
        exact ⟨Tree.bin pl pr, rfl, (ListRel.junc_sum_inr (graph fun _ : A => (1 : Nat)) ListRel.plus (pl.size, pr.size) r).mp hfv⟩

/-- **Reflection**: `⦇[tip,bin]⦈ = 𝟙` — what collapses `H = ⦇h⦈·⦇T⦈°` to `⦇T⦈°` whenever the
    refolding algebra is the constructor itself. -/
public theorem cataR_con : cataR (graph (con (A := A))) = 𝟙 (dTree A) := by
  apply hom_ext; intro t
  induction t with
  | tip a => exact fun r => ⟨Eq.symm, Eq.symm⟩
  | bin l r ihl ihr =>
    intro res
    constructor
    · rintro ⟨rl, rr, hl, hr, hcon⟩
      obtain rfl : l = rl := (ihl rl).mp hl
      obtain rfl : r = rr := (ihr rr).mp hr
      exact (hcon : res = Tree.bin l r).symm
    · intro (h : Tree.bin l r = res)
      exact ⟨l, r, (ihl l).mpr rfl, (ihr r).mpr rfl, h.symm⟩

/-! ## The datatype as a relator: `tree(R)`

  `tree A` is a datatype in its LABEL, so it is the object part of a relator and not merely an
  object at each `A` — the same reading `AOP.A6_RoseTree.roseRelator` gives the rose tree.  Bundled
  here, the picture of a statement over `tree A` draws ONE lane `tree` over the label wire, where an
  unbundled `dTree A` leaves the reader an object nothing peels. -/

/-- Elementwise lifting on tip trees: the same shape, each TIP's label related by `R` — a node
    carries nothing, so it contributes no condition of its own. -/
@[expose] public def treeP {B : Type} (R : dA A ⟶ dA B) : Tree A → Tree B → Prop
  | Tree.tip a, Tree.tip b => R a b
  | Tree.tip _, Tree.bin _ _ => False
  | Tree.bin _ _, Tree.tip _ => False
  | Tree.bin l r, Tree.bin l' r' => treeP R l l' ∧ treeP R r r'

/-- The relator's action `tree(R) : tree A⟶tree B`. -/
@[expose] public def tree {B : Type} (R : dA A ⟶ dA B) : dTree A ⟶ dTree B := treeP R

public theorem treeP_id : ∀ x y : Tree A, treeP (𝟙 (dA A)) x y ↔ x = y
  | Tree.tip a, Tree.tip b =>
      ⟨fun h => by rw [show a = b from h], fun h => by cases h; rfl⟩
  | Tree.tip _, Tree.bin _ _ => ⟨False.elim, fun h => nomatch h⟩
  | Tree.bin _ _, Tree.tip _ => ⟨False.elim, fun h => nomatch h⟩
  | Tree.bin l r, Tree.bin l' r' =>
      ⟨fun h => by rw [(treeP_id l l').mp h.1, (treeP_id r r').mp h.2],
       fun h => by cases h; exact ⟨(treeP_id l l).mpr rfl, (treeP_id r r).mpr rfl⟩⟩

/-- `tree(𝟙) = 𝟙`. -/
public theorem tree_id : tree (𝟙 (dA A)) = 𝟙 (dTree A) := hom_ext treeP_id

public theorem treeP_comp {B C : Type} (R : dA A ⟶ dA B) (S : dA B ⟶ dA C) :
    ∀ (x : Tree A) (z : Tree C), treeP (R ≫ S) x z ↔ ∃ y, treeP R x y ∧ treeP S y z
  | Tree.tip _, Tree.tip _ =>
      ⟨fun ⟨b, hR, hS⟩ => ⟨Tree.tip b, hR, hS⟩,
       fun ⟨y, h1, h2⟩ => by cases y with
        | tip b => exact ⟨b, h1, h2⟩
        | bin _ _ => exact h1.elim⟩
  | Tree.tip _, Tree.bin _ _ =>
      ⟨False.elim, fun ⟨y, h1, h2⟩ => by cases y with
        | tip _ => exact h2
        | bin _ _ => exact h1⟩
  | Tree.bin _ _, Tree.tip _ =>
      ⟨False.elim, fun ⟨y, h1, h2⟩ => by cases y with
        | tip _ => exact h1
        | bin _ _ => exact h2⟩
  | Tree.bin l r, Tree.bin l' r' => by
      constructor
      · rintro ⟨hl, hr⟩
        obtain ⟨m, hm, hm'⟩ := (treeP_comp R S l l').mp hl
        obtain ⟨n, hn, hn'⟩ := (treeP_comp R S r r').mp hr
        exact ⟨Tree.bin m n, ⟨hm, hn⟩, hm', hn'⟩
      · rintro ⟨y, h1, h2⟩
        cases y with
        | tip _ => exact h1.elim
        | bin m n =>
            exact ⟨(treeP_comp R S l l').mpr ⟨m, h1.1, h2.1⟩,
                   (treeP_comp R S r r').mpr ⟨n, h1.2, h2.2⟩⟩

/-- `tree(RS) = tree(R) tree(S)`. -/
public theorem tree_comp {B C : Type} (R : dA A ⟶ dA B) (S : dA B ⟶ dA C) :
    tree (R ≫ S) = tree R ≫ tree S := hom_ext (treeP_comp R S)

public theorem treeP_mono {B : Type} {R S : dA A ⟶ dA B} (h : ∀ a b, R a b → S a b) :
    ∀ x y, treeP R x y → treeP S x y
  | Tree.tip a, Tree.tip b, hxy => h a b hxy
  | Tree.tip _, Tree.bin _ _, hxy => hxy.elim
  | Tree.bin _ _, Tree.tip _, hxy => hxy.elim
  | Tree.bin l r, Tree.bin l' r', hxy =>
      ⟨treeP_mono h l l' hxy.1, treeP_mono h r r' hxy.2⟩

/-- `R ⊑ S ⟹ tree(R) ⊑ tree(S)` — `tree` is monotonic. -/
public theorem tree_mono {B : Type} {R S : dA A ⟶ dA B} (h : R ⊑ S) : tree R ⊑ tree S :=
  le_iff.mpr (treeP_mono (le_iff.mp h))

public theorem treeP_recip {B : Type} (R : dA A ⟶ dA B) :
    ∀ (y : Tree B) (x : Tree A), treeP R° y x ↔ treeP R x y
  | Tree.tip _, Tree.tip _ => Iff.rfl
  | Tree.tip _, Tree.bin _ _ => Iff.rfl
  | Tree.bin _ _, Tree.tip _ => Iff.rfl
  | Tree.bin l r, Tree.bin l' r' =>
      ⟨fun h => ⟨(treeP_recip R l l').mp h.1, (treeP_recip R r r').mp h.2⟩,
       fun h => ⟨(treeP_recip R l l').mpr h.1, (treeP_recip R r r').mpr h.2⟩⟩

/-- `tree(R°) = tree(R)°` — `tree` preserves converse. -/
public theorem tree_recip {B : Type} (R : dA A ⟶ dA B) : tree R° = (tree R)° :=
  hom_ext (treeP_recip R)

/-- `tree` BUNDLED as a relator, the lane the bracketing section's pictures draw over their label
    wire — one wire `tree`, one object `A`, where `tree A` alone is an object with no reading. -/
@[expose] public def treeRelator : Relator RelSet.{0} RelSet.{0} where
  obj a := dTree a.carrier
  map R := tree R
  map_id _ := tree_id
  map_comp R S := tree_comp R S
  map_mono h := tree_mono h

/-- B&dM §2.7 type functor on arrows: `T(f) = ⦇αʙ F(f,𝟙)⦈`, here `tree(f) = ⦇[f tip, bin]⦈` — `f` on
    each label, then the constructors of `tree B`.  Constructive: no choice. -/
public theorem tree_cata {B : Type} (R : dA A ⟶ dA B) :
    tree R = relCata (junc (sumCop (dA A) (⟨Tree B × Tree B⟩ : RelSet.{0}))
        (R ≫ graph (Tree.tip (A := B)))
        (graph (fun p : Tree B × Tree B => Tree.bin p.1 p.2)) : Alg (F A) (dTree B)) := by
  rw [← cataR_eq_relCata]
  refine hom_ext fun t => ?_
  induction t with
  | tip a =>
    intro u
    cases u with
    | tip b =>
      show R a b ↔ _
      unfold cataR; rw [cataTreeFold_tip, ListRel.junc_sum_inl]
      exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨c, h, e⟩ => by cases e; exact h⟩
    | bin l r =>
      show False ↔ _
      unfold cataR; rw [cataTreeFold_tip, ListRel.junc_sum_inl]
      exact ⟨False.elim, fun ⟨c, _, e⟩ => nomatch e⟩
  | bin l r ihl ihr =>
    intro u
    cases u with
    | tip b =>
      show False ↔ _
      unfold cataR; rw [cataTreeFold_bin]
      refine ⟨False.elim, fun ⟨rl, rr, _, _, h⟩ => ?_⟩
      rw [ListRel.junc_sum_inr] at h
      exact nomatch (h : Tree.tip b = Tree.bin rl rr)
    | bin l' r' =>
      show treeP R l l' ∧ treeP R r r' ↔ _
      unfold cataR; rw [cataTreeFold_bin]
      constructor
      · rintro ⟨hl, hr⟩
        refine ⟨l', r', (ihl l').mp hl, (ihr r').mp hr, ?_⟩
        rw [ListRel.junc_sum_inr]; rfl
      · rintro ⟨rl, rr, hl, hr, h⟩
        rw [ListRel.junc_sum_inr] at h
        cases (h : Tree.bin l' r' = Tree.bin rl rr)
        exact ⟨(ihl _).mpr hl, (ihr _).mpr hr⟩

end Freyd.Alg.RelSet.TT

-- printing-only: the note's names for this section's declarations.
open Lean PrettyPrinter in
/-- The tip-tree relator is the note's lane `tree` as much as the rose tree's is: which of the two
    datatypes a section's trees are is the section's business, not the wire's.  A rule, not a
    rename: `TT.tree`, the action on arrows, already holds the name in `TT`. -/
@[app_unexpander Freyd.Alg.RelSet.TT.treeRelator] public meta def Freyd.Alg.RelSet.TT.unexpandTreeRelator : Unexpander
  | `($_:ident) => `($(mkIdent `tree))
  | _ => throw ()
open Lean PrettyPrinter in
@[app_unexpander Freyd.Alg.RelSet.TT.Tree] public meta def Freyd.Alg.RelSet.TT.unexpandTreeType : Unexpander
  | `($_ $A) => `($(mkIdent `tree) $A)
  | _ => throw ()
-- The label summand of `F X = A + X²` is the label type itself; `≤` on `Int` is its operator.
open Lean PrettyPrinter in
@[app_unexpander Freyd.Alg.RelSet.TT.dA] public meta def Freyd.Alg.RelSet.TT.unexpandTTdA : Unexpander
  | `($_ $a) => `($a)
  | _ => throw ()
