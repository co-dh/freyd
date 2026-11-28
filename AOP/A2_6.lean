/-
  Bird & de Moor, *Algebra of Programming* §2.6  Initial algebras, p.47: what `h = ⦇c,f⦈` says on
  the naturals.  `Nat ::= zero | succ Nat` declares `α = [zero,succ] : F(Nat) ⟶ Nat` the initial
  algebra of `F(A) = 1+A`, `F(h) = 𝟙+h` (p.46); the book spells the homomorphism condition out:

    αh = F(h)[c,f]  ⟺  zero h = c  and  succ h = h f

  Diagram order throughout: B&dM's `h·α = [c,f]·Fh` is `αh = F(h)[c,f]` here.  The book's chain
  is of equivalences between equations; each of its first four steps rewrites ONE side by an
  equation of arrows, so each is its own `nat_fold_spec_step<k>` equation (the note draws them),
  and the last, cancellation, is the one step that is an `↔` between equations.
-/
module

public import AOP.A5_5
-- the concrete `Rel(Set)` model of `Nat` below: its `junc` case lemmas live with the list combinators
public import AOP.A5_6_ListCombinators
public import AOP.A7_2_RelSet

namespace Freyd.Alg

universe u

variable {𝒜 : Type u} [PositiveTabularUnitaryUnguardedDivisionPowerAllegory 𝒜]

/-- B&dM p.46: the functor of `Nat`, `F(A) = 1+A`, `F(h) = 𝟙+h`, on the chosen coproducts. -/
@[expose] public abbrev Nat.F : Relator 𝒜 𝒜 :=
  Relator.sum (Relator.const (UnitaryAllegory.unit_obj (𝒜 := 𝒜))) (Relator.idRelator 𝒜)

/-- The chosen coproduct `1+x`, whose injections are `inl`, `inr`. -/
@[expose] public abbrev natCop (x : 𝒜) :=
  PositiveAllegory.has_coproduct (UnitaryAllegory.unit_obj (𝒜 := 𝒜)) x

variable [I : InitialAlgebra (Nat.F (𝒜 := 𝒜))]

/-- B&dM p.46: `zero = inl α`, the constant the declaration `Nat ::= zero | succ Nat` names. -/
@[expose] public def Nat.zero : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ I.t := (natCop I.t).u₁ ≫ I.α

/-- B&dM p.46: `succ = inr α`. -/
@[expose] public def Nat.succ : I.t ⟶ I.t := (natCop I.t).u₂ ≫ I.α

/-- p.47, step 1 {definition of F}: `F(h)[c,f] = (𝟙+h)[c,f]`. -/
public theorem Nat.nat_fold_spec_step1 {A : 𝒜} (h : I.t ⟶ A)
    (c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A) (f : A ⟶ A) :
    Nat.F.map h ≫ junc (natCop A) c f
      = sumMap (natCop I.t) (natCop A) (𝟙 (UnitaryAllegory.unit_obj (𝒜 := 𝒜))) h
          ≫ junc (natCop A) c f := rfl

/-- p.47, step 2 {coproduct}: `(𝟙+h)[c,f] = [c,hf]`. -/
public theorem Nat.nat_fold_spec_step2 {A : 𝒜} (h : I.t ⟶ A)
    (c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A) (f : A ⟶ A) :
    sumMap (natCop I.t) (natCop A) (𝟙 (UnitaryAllegory.unit_obj (𝒜 := 𝒜))) h
        ≫ junc (natCop A) c f = junc (natCop I.t) c (h ≫ f) := by
  rw [sumMap_junc, Cat.id_comp]

/-- p.47, step 3 {since α = [zero,succ]}: `αh = [zero,succ]h`. -/
public theorem Nat.nat_fold_spec_step3 {A : 𝒜} (h : I.t ⟶ A) :
    I.α ≫ h = junc (natCop I.t) Nat.zero Nat.succ ≫ h :=
  congrArg (· ≫ h) (junc_unique (natCop I.t) (R := Nat.zero) (S := Nat.succ) rfl rfl)

/-- p.47, step 4 {coproduct}: `[zero,succ]h = [zero h,succ h]`. -/
public theorem Nat.nat_fold_spec_step4 {A : 𝒜} (h : I.t ⟶ A) :
    junc (natCop I.t) Nat.zero Nat.succ ≫ h = junc (natCop I.t) (Nat.zero ≫ h) (Nat.succ ≫ h) :=
  junc_comp (natCop I.t) Nat.zero Nat.succ h

/-- p.47, step 5 {cancellation}: `[zero h,succ h] = [c,hf]` iff the arms agree, since
    `inl[P,Q] = P` and `inr[P,Q] = Q`. -/
public theorem Nat.nat_fold_spec_step5 {A : 𝒜} (h : I.t ⟶ A)
    (c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A) (f : A ⟶ A) :
    junc (natCop I.t) (Nat.zero ≫ h) (Nat.succ ≫ h) = junc (natCop I.t) c (h ≫ f)
      ↔ Nat.zero ≫ h = c ∧ Nat.succ ≫ h = h ≫ f := by
  constructor
  · intro e
    exact ⟨(u₁_junc (natCop I.t) _ _).symm.trans (e ▸ u₁_junc (natCop I.t) c (h ≫ f)),
      (u₂_junc (natCop I.t) _ _).symm.trans (e ▸ u₂_junc (natCop I.t) c (h ≫ f))⟩
  · rintro ⟨e₁, e₂⟩; rw [e₁, e₂]

-- The exporter draws arrows, not an `↔` of equations: these two draw step 5's right side, one
-- equation each, and the `⟺` between it and the left is `nat_fold_spec_step5` itself.
/-- p.47, step 5, the `zero` arm of the right side: `zero h = c`. -/
public theorem Nat.nat_fold_spec_step5_zero {A : 𝒜} {h : I.t ⟶ A}
    {c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A} {f : A ⟶ A}
    (e : junc (natCop I.t) (Nat.zero ≫ h) (Nat.succ ≫ h) = junc (natCop I.t) c (h ≫ f)) :
    Nat.zero ≫ h = c :=
  ((Nat.nat_fold_spec_step5 h c f).mp e).1

/-- p.47, step 5, the `succ` arm of the right side: `succ h = h f`. -/
public theorem Nat.nat_fold_spec_step5_succ {A : 𝒜} {h : I.t ⟶ A}
    {c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A} {f : A ⟶ A}
    (e : junc (natCop I.t) (Nat.zero ≫ h) (Nat.succ ≫ h) = junc (natCop I.t) c (h ≫ f)) :
    Nat.succ ≫ h = h ≫ f :=
  ((Nat.nat_fold_spec_step5 h c f).mp e).2

/-- **B&dM p.47**: `h = ⦇c,f⦈` on the naturals, spelled out — `h` is an F-homomorphism from
    `α = [zero,succ]` to `[c,f]` iff `zero h = c` and `succ h = h f`.  Steps 1–5. -/
public theorem Nat.nat_fold_spec {A : 𝒜} (h : I.t ⟶ A)
    (c : UnitaryAllegory.unit_obj (𝒜 := 𝒜) ⟶ A) (f : A ⟶ A) :
    I.α ≫ h = Nat.F.map h ≫ junc (natCop A) c f ↔ Nat.zero ≫ h = c ∧ Nat.succ ≫ h = h ≫ f := by
  rw [Nat.nat_fold_spec_step1, Nat.nat_fold_spec_step2, Nat.nat_fold_spec_step3, Nat.nat_fold_spec_step4]
  exact Nat.nat_fold_spec_step5 h c f

end Freyd.Alg

/-! ## `Nat` in `Rel(Set)` and its folds

  `Nat` with `α = [zero,succ]` is the initial algebra of `F(X) = 1+X` in `Rel(Set)`; the fold of
  any `[c,f]` is `n ↦ fⁿ(c)` (`foldn_cata`), and the table of `F`-algebras on `Nat` are instances. -/

namespace Freyd.Alg.RelSet

open Freyd.Alg.RelSet.ListRel (junc_sum_inl junc_sum_inr)

/-- `R+S` on the left summand: `(R+S)(inl x) = inl (R x)`. -/
public theorem sumMap_inl {A B a' b' : RelSet.{0}} (R : A ⟶ a') (S : B ⟶ b') (x : A.carrier)
    (v : a'.carrier ⊕ b'.carrier) :
    sumMap (sumCop A B) (sumCop a' b') R S (Sum.inl x) v ↔ ∃ y, R x y ∧ v = Sum.inl y := by
  unfold sumMap; rw [junc_sum_inl]; exact Iff.rfl

/-- `R+S` on the right summand: `(R+S)(inr x) = inr (S x)`. -/
public theorem sumMap_inr {A B a' b' : RelSet.{0}} (R : A ⟶ a') (S : B ⟶ b') (x : B.carrier)
    (v : a'.carrier ⊕ b'.carrier) :
    sumMap (sumCop A B) (sumCop a' b') R S (Sum.inr x) v ↔ ∃ y, S x y ∧ v = Sum.inr y := by
  unfold sumMap; rw [junc_sum_inr]; exact Iff.rfl

/-- `F(X) = 1+X` of `Nat`, in `Rel(Set)`. -/
@[expose] public abbrev natF : Relator RelSet.{0} RelSet.{0} := Nat.F

/-- `α = [zero,succ]` as a function: `inl () ↦ 0`, `inr n ↦ n+1`. -/
@[expose] public def natCon : Unit ⊕ Nat → Nat
  | Sum.inl _ => 0
  | Sum.inr n => n + 1

/-- `F(R)` on the left summand: `F(R)(inl ()) = inl ()`. -/
public theorem natF_map_inl {C c' : RelSet.{0}} (h : C ⟶ c') (v : (natF.obj c').carrier) :
    (natF.map h : natF.obj C ⟶ natF.obj c') (Sum.inl ()) v ↔ v = Sum.inl () :=
  (sumMap_inl (𝟙 _) h () v).trans ⟨fun ⟨_, h1, h2⟩ => by cases h1; exact h2, fun h => ⟨(), rfl, h⟩⟩

/-- `F(R)` on the right summand: `F(R)(inr a) = inr (R a)`. -/
public theorem natF_map_inr {C c' : RelSet.{0}} (h : C ⟶ c') (a : C.carrier) (v : (natF.obj c').carrier) :
    (natF.map h : natF.obj C ⟶ natF.obj c') (Sum.inr a) v ↔ ∃ b, h a b ∧ v = Sum.inr b :=
  sumMap_inr (𝟙 _) h a v

/-- The structural fold of `f : 1+C ⟶ C` over `Nat`, defined directly from the algebra relation. -/
@[expose] public def natFold {C : RelSet.{0}} (f : natF.obj C ⟶ C) : Nat → C.carrier → Prop
  | 0 => fun r => f (Sum.inl ()) r
  | n + 1 => fun r => ∃ r', natFold f n r' ∧ f (Sum.inr r') r

public theorem natFold_total {C : RelSet.{0}} (f : natF.obj C ⟶ C) (hf : Map f) :
    ∀ n : Nat, ∃ r, natFold f n r
  | 0 => entire_total hf.1 (Sum.inl ())
  | n + 1 => by
    obtain ⟨r', hr'⟩ := natFold_total f hf n
    obtain ⟨r, hr⟩ := entire_total hf.1 (Sum.inr r')
    exact ⟨r, r', hr', hr⟩

public theorem natFold_functional {C : RelSet.{0}} (f : natF.obj C ⟶ C) (hf : Map f) :
    ∀ (n : Nat) (r r' : C.carrier), natFold f n r → natFold f n r' → r = r'
  | 0, r, r', h1, h2 => simple_uniq hf.2 h1 h2
  | n + 1, r, r', h1, h2 => by
    obtain ⟨s, hs, hfs⟩ := h1
    obtain ⟨s', hs', hfs'⟩ := h2
    have hss : s = s' := natFold_functional f hf n s s' hs hs'
    subst hss
    exact simple_uniq hf.2 hfs hfs'

public theorem natFold_map {C : RelSet.{0}} (f : natF.obj C ⟶ C) (hf : Map f) :
    Map (a := (⟨Nat⟩ : RelSet.{0})) (b := C) (natFold f) := by
  refine ⟨?_, ?_⟩
  · show dom (natFold f) = Cat.id (⟨Nat⟩ : RelSet.{0})
    apply hom_ext; intro n n'
    refine ⟨fun h => h.1, fun (h : n = n') => ⟨h, ?_⟩⟩
    subst h
    obtain ⟨r, hr⟩ := natFold_total f hf n
    exact ⟨r, hr, hr⟩
  · refine le_iff.mpr fun r r' h => ?_
    obtain ⟨n, h1, h2⟩ := h
    exact natFold_functional f hf n r r' h1 h2

/-- The initial `F`-algebra structure on `Nat` in `Rel(Set)`. -/
@[expose, instance] public def natInitial : InitialAlgebra natF where
  t := ⟨Nat⟩
  α := graph natCon
  α_map := graph_map natCon
  cata f _ := natFold f
  cata_map f hf := natFold_map f hf
  cata_comm f hf := by
    apply hom_ext; intro u r
    cases u with
    | inl d =>
      cases d
      constructor
      · rintro ⟨n, rfl, h⟩
        exact ⟨Sum.inl (), (natF_map_inl _ _).mpr rfl, h⟩
      · rintro ⟨v, hv, h⟩
        rw [natF_map_inl] at hv; subst hv
        exact ⟨0, rfl, h⟩
    | inr p =>
      constructor
      · rintro ⟨n, rfl, r', hr', hf'⟩
        exact ⟨Sum.inr r', (natF_map_inr _ _ _).mpr ⟨r', hr', rfl⟩, hf'⟩
      · rintro ⟨v, hv, hf'⟩
        obtain ⟨b, hb, rfl⟩ := (natF_map_inr _ _ _).mp hv
        exact ⟨(id p : Nat) + 1, rfl, b, hb, hf'⟩
  cata_unique f hf h hmap hcomm := by
    apply hom_ext; intro n
    induction n with
    | zero =>
      intro r
      have key := congrFun (congrFun hcomm (Sum.inl ())) r
      constructor
      · intro hh
        have hlhs : (graph natCon ≫ h) (Sum.inl ()) r := ⟨0, rfl, hh⟩
        rw [key] at hlhs
        obtain ⟨v, hv, hfv⟩ := hlhs
        rw [natF_map_inl] at hv; subst hv
        exact hfv
      · intro hc
        have hrhs : (natF.map h ≫ f) (Sum.inl ()) r := ⟨Sum.inl (), (natF_map_inl _ _).mpr rfl, hc⟩
        rw [← key] at hrhs
        obtain ⟨n, hn, hh⟩ := hrhs
        subst hn; exact hh
    | succ n ih =>
      intro r
      have key := congrFun (congrFun hcomm (Sum.inr n)) r
      constructor
      · intro hh
        have hlhs : (graph natCon ≫ h) (Sum.inr n) r := ⟨n + 1, rfl, hh⟩
        rw [key] at hlhs
        obtain ⟨v, hv, hfv⟩ := hlhs
        obtain ⟨q, hq, rfl⟩ := (natF_map_inr _ _ _).mp hv
        exact ⟨q, (ih q).mp hq, hfv⟩
      · intro hc
        obtain ⟨r', hr', hfr'⟩ := hc
        have hrhs : (natF.map h ≫ f) (Sum.inr n) r :=
          ⟨Sum.inr r', (natF_map_inr _ _ _).mpr ⟨r', (ih r').mpr hr', rfl⟩, hfr'⟩
        rw [← key] at hrhs
        obtain ⟨k, hk, hh⟩ := hrhs
        subst hk; exact hh

/-- `fⁿ(c)`: `f` applied `n` times to `c`. -/
@[expose] public def iter {A : Type} (f : A → A) (c : A) : Nat → A
  | 0 => c
  | n + 1 => f (iter f c n)

/-- **`⦇[c,f]⦈(n) = fⁿ(c)`**: every algebra of `1+X` on `A` is `[c,f]` with a point `c : 1⟶A` and
    any `f : A⟶A`, and its fold sends `n` to `f` applied `n` times to `c`. -/
public theorem foldn_cata {A : Type} (c : A) (f : A → A) :
    (graph (iter f c) : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨A⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨A⟩ : RelSet.{0})) (graph fun _ => c) (graph f)
            : Alg natF (⟨A⟩ : RelSet.{0}))⦈ := by
  refine (relCata_UP natInitial _ _).mp ?_
  apply hom_ext; intro u r
  cases u with
  | inl d =>
    cases d
    constructor
    · rintro ⟨n, rfl, h⟩
      exact ⟨Sum.inl (), (natF_map_inl _ _).mpr rfl, (junc_sum_inl _ _ _ _).mpr h⟩
    · rintro ⟨v, hv, h⟩
      rw [natF_map_inl] at hv; subst hv
      exact ⟨(0 : Nat), rfl, (junc_sum_inl (graph fun _ => c) (graph f) () r).mp h⟩
  | inr p =>
    constructor
    · rintro ⟨n, rfl, h⟩
      exact ⟨Sum.inr (iter f c p), (natF_map_inr _ _ _).mpr ⟨_, rfl, rfl⟩,
        (junc_sum_inr _ _ _ _).mpr h⟩
    · rintro ⟨v, hv, h⟩
      obtain ⟨b, hb, rfl⟩ := (natF_map_inr _ _ _).mp hv
      subst hb
      exact ⟨(id p : Nat) + 1, rfl, (junc_sum_inr (graph fun _ => c) (graph f) _ r).mp h⟩

/-- `zero = inl α` is the constant `0`. -/
public theorem zero_eq :
    (Nat.zero : UnitaryAllegory.unit_obj (𝒜 := RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}))
      = graph fun _ => (0 : Nat) := by
  apply hom_ext; intro x y
  exact ⟨fun ⟨z, hz, hy⟩ => by subst hz; exact hy, fun h => ⟨_, rfl, h⟩⟩

/-- `succ = inr α` is `n ↦ n+1`. -/
public theorem succ_eq :
    (Nat.succ : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0})) = graph fun n : Nat => n + 1 := by
  apply hom_ext; intro x y
  exact ⟨fun ⟨z, hz, hy⟩ => by subst hz; exact hy, fun h => ⟨_, rfl, h⟩⟩

/-- **`(+m) = ⦇[m,succ]⦈`** (B&dM p.5, `plus m = foldn(m, succ)`). -/
public theorem plus_cata (m : Nat) :
    (graph fun n : Nat => n + m : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Nat⟩ : RelSet.{0})) (graph fun _ => m) Nat.succ
            : Alg natF (⟨Nat⟩ : RelSet.{0}))⦈ := by
  rw [succ_eq]
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata m (· + 1))
  induction n with
  | zero => exact Nat.zero_add m
  | succ n ih => show _ = iter _ m n + 1; omega

/-- **`(×m) = ⦇[0,(+m)]⦈`**. -/
public theorem times_cata (m : Nat) :
    (graph fun n : Nat => n * m : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Nat⟩ : RelSet.{0})) Nat.zero (graph fun n => n + m)
            : Alg natF (⟨Nat⟩ : RelSet.{0}))⦈ := by
  rw [zero_eq]
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata 0 (· + m))
  induction n with
  | zero => exact Nat.zero_mul m
  | succ n ih => show _ = iter _ 0 n + m; rw [← ih, Nat.succ_mul]

/-- **`(m^) = ⦇[1,(×m)]⦈`**. -/
public theorem pow_cata (m : Nat) :
    (graph fun n : Nat => m ^ n : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Nat⟩ : RelSet.{0})) (graph fun _ => 1) (graph fun n => n * m)
            : Alg natF (⟨Nat⟩ : RelSet.{0}))⦈ := by
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata 1 (· * m))
  induction n with
  | zero => rfl
  | succ n ih => show _ = iter _ 1 n * m; rw [← ih, Nat.pow_succ]

/-- **`even = ⦇[true,not]⦈`**. -/
public theorem even_cata :
    (graph fun n : Nat => n % 2 == 0 : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨Bool⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Bool⟩ : RelSet.{0})) (graph fun _ => true) (graph not)
            : Alg natF (⟨Bool⟩ : RelSet.{0}))⦈ := by
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata true not)
  induction n with
  | zero => rfl
  | succ n ih =>
    show _ = not (iter _ true n); rw [← ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

/-- **`⦇[c,𝟙]⦈ = const c`**. -/
public theorem const_cata {A : Type} (c : A) :
    (graph fun _ : Nat => c : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨A⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨A⟩ : RelSet.{0})) (graph fun _ => c) (𝟙 (⟨A⟩ : RelSet.{0}))
            : Alg natF (⟨A⟩ : RelSet.{0}))⦈ := by
  rw [← graph_id]
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata c fun x => x)
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- **`⦇[zero,succ]⦈ = 𝟙`**: the fold of the initial algebra's own constructors. -/
public theorem id_cata :
    (𝟙 (⟨Nat⟩ : RelSet.{0}))
      = ⦇(junc (natCop (⟨Nat⟩ : RelSet.{0})) Nat.zero Nat.succ : Alg natF (⟨Nat⟩ : RelSet.{0}))⦈ := by
  rw [zero_eq, succ_eq, ← graph_id]
  refine Eq.trans (congrArg graph (funext fun n => ?_)) (foldn_cata 0 (· + 1))
  induction n with
  | zero => rfl
  | succ n ih => show _ = iter _ 0 n + 1; rw [← ih]

/-- **`⦇g⦈(n) = (inr g)ⁿ(inl g)`**: the fold of a map `g : 1+B⟶B` starts at the point `inl g` and applies
    `g` after `inr` once per `succ`, because `g = [inl g, inr g]`. -/
public theorem map_cata {B : Type} (g : Unit ⊕ B → B) :
    (graph (iter (fun b => g (Sum.inr b)) (g (Sum.inl ()))) : (⟨Nat⟩ : RelSet.{0}) ⟶ (⟨B⟩ : RelSet.{0}))
      = ⦇(graph g : Alg natF (⟨B⟩ : RelSet.{0}))⦈ := by
  have h : (graph g : natF.obj (⟨B⟩ : RelSet.{0}) ⟶ (⟨B⟩ : RelSet.{0}))
      = junc (natCop (⟨B⟩ : RelSet.{0})) (graph fun _ => g (Sum.inl ())) (graph fun b => g (Sum.inr b)) := by
    apply hom_ext; intro u r
    cases u with
    | inl d => cases d; exact (junc_sum_inl (graph fun _ => g (Sum.inl ())) (graph fun b => g (Sum.inr b)) () r).symm
    | inr b => exact (junc_sum_inr (graph fun _ => g (Sum.inl ())) (graph fun b => g (Sum.inr b)) b r).symm
  exact h ▸ foldn_cata (g (Sum.inl ())) fun b => g (Sum.inr b)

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
        (junc_sum_inl _ _ _ _).mpr (Nat.le_zero.mp h)⟩
    · rintro ⟨v, hv, h⟩
      rw [natF_map_inl] at hv; subst hv
      have h1 := (junc_sum_inl _ _ _ _).mp h
      exact ⟨_, rfl, Nat.le_zero.mpr h1⟩
  | inr p =>
    constructor
    · rintro ⟨n, rfl, h⟩
      rcases Nat.le_succ_iff.mp h with hr | hr
      · exact ⟨Sum.inr r, (natF_map_inr _ _ _).mpr ⟨r, hr, rfl⟩,
          (junc_sum_inr _ _ _ _).mpr (Or.inr rfl)⟩
      · exact ⟨Sum.inr p, (natF_map_inr _ _ _).mpr ⟨_, Nat.le_refl _, rfl⟩,
          (junc_sum_inr _ _ _ _).mpr (Or.inl hr)⟩
    · rintro ⟨v, hv, h⟩
      obtain ⟨b, hb, rfl⟩ := (natF_map_inr _ _ _).mp hv
      have h1 := (junc_sum_inr _ _ _ _).mp h
      rcases h1 with h2 | h2
      · exact ⟨_, rfl, Nat.le_trans (Nat.le_of_eq h2) (Nat.succ_le_succ hb)⟩
      · exact ⟨_, rfl, Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.le_succ_of_le hb)⟩

end Freyd.Alg.RelSet
