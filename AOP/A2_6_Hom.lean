/-
  Bird & de Moor, *Algebra of Programming* §2.6, p.46: the `F`-homomorphisms `h : [c,s] ⟶ [d,t]` of
  `F(X) = 1+X`, `αh = F(h)[d,t]`, between algebras none of which is initial.  On functions this
  is `h(c) = d` and `h(s(x)) = t(h(x))` (`isFHom_alg`), and each example below is that pair of
  equations, checked by `decide` on a finite carrier.
-/
module

public import AOP.A2_6
public import AOP.A5_5_AlgCat
public import AOP.A6_1_RelSet

namespace Freyd.Alg.RelSet

open Freyd.Alg

/-- The algebra `[c,s] : 1+A ⟶ A` of `F(X) = 1+X` with point `c` and step `s`. -/
@[expose] public def alg {A : Type} (c : A) (s : A → A) : natF.obj (⟨A⟩ : RelSet.{0}) ⟶ ⟨A⟩ :=
  junc (natCop (⟨A⟩ : RelSet.{0})) (graph fun _ => c) (graph s)

/-- A function is determined by its graph. -/
theorem graph_inj {A B : RelSet.{0}} {f g : A.carrier → B.carrier} (e : graph f = graph g) : f = g :=
  funext fun x => by
    have h := congrFun (congrFun e x) (g x)
    rw [graph_apply, graph_apply] at h
    exact (h.mpr rfl).symm

/-- `h : [c,s] ⟶ [d,t]` is an `F`-homomorphism iff `h(c) = d` and `h(s(x)) = t(h(x))`. -/
public theorem isFHom_alg {A B : Type} (c : A) (s : A → A) (d : B) (t : B → B) (h : A → B) :
    IsFHom (F := natF) (alg c s) (alg d t) (graph h : (⟨A⟩ : RelSet.{0}) ⟶ ⟨B⟩)
      ↔ h c = d ∧ ∀ x, h (s x) = t (h x) := by
  unfold IsFHom alg
  show _ = sumMap (natCop (⟨A⟩ : RelSet.{0})) (natCop (⟨B⟩ : RelSet.{0}))
    (𝟙 (UnitaryAllegory.unit_obj (𝒜 := RelSet.{0}))) (graph h) ≫ _ ↔ _
  rw [junc_comp, sumMap_junc, Cat.id_comp, graph_comp, graph_comp, graph_comp]
  constructor
  · intro e
    have e1 := congrArg ((natCop (⟨A⟩ : RelSet.{0})).u₁ ≫ ·) e
    have e2 := congrArg ((natCop (⟨A⟩ : RelSet.{0})).u₂ ≫ ·) e
    simp only [u₁_junc] at e1
    simp only [u₂_junc] at e2
    exact ⟨congrFun (graph_inj e1) (), fun x => congrFun (graph_inj e2) x⟩
  · rintro ⟨e1, e2⟩
    subst e1
    rw [show (fun x => h (s x)) = fun x => t (h x) from funext e2]


public inductive Dir | N | E | S | W
public inductive Axis | V | H
public inductive Light | red | green | yellow
public inductive Sig | stop | go

open Dir Axis Light Sig

@[expose] public def turnR : Dir -> Dir | N => E | E => S | S => W | W => N
@[expose] public def axis : Dir -> Axis | N => V | S => V | E => H | W => H
@[expose] public def flip : Axis -> Axis | V => H | H => V
@[expose] public def next : Light -> Light | red => green | green => yellow | yellow => red
/-- `s ↦` the letter `a`s of `s`, in order. -/
@[expose] public def keepA (s : String) : String := String.ofList (s.toList.filter (· = 'a'))
/-- `s` ends in the letter `b`. -/
@[expose] public def endsB (s : String) : Bool := s.toList.getLast? == some 'b'
@[expose] public def sig : Light -> Sig | red => stop | yellow => stop | green => go

public theorem dir_axis_hom :
    IsFHom (F := natF) (alg N turnR) (alg V flip) (graph axis : (⟨Dir⟩ : RelSet.{0}) ⟶ ⟨Axis⟩) :=
  (isFHom_alg ..).mpr ⟨rfl, fun x => by cases x <;> rfl⟩

public theorem light_sig_not_hom (t : Sig -> Sig) :
    ¬ IsFHom (F := natF) (alg red next) (alg stop t) (graph sig : (⟨Light⟩ : RelSet.{0}) ⟶ ⟨Sig⟩) := by
  rw [isFHom_alg]
  rintro ⟨-, h⟩
  have a := h red
  have b := h yellow
  cases e : t stop <;> simp_all [sig, next]

public theorem keep_a_hom :
    IsFHom (F := natF) (alg "" (· ++ "ab")) (alg "" (· ++ "a"))
      (graph keepA : (⟨String⟩ : RelSet.{0}) ⟶ ⟨String⟩) :=
  (isFHom_alg ..).mpr ⟨by decide +kernel, fun x => by
    unfold keepA
    rw [String.toList_append, List.filter_append, String.ofList_append]
    congr 1⟩

public theorem ends_b_hom :
    IsFHom (F := natF) (alg "" (· ++ "ab")) (alg false fun _ => true)
      (graph endsB : (⟨String⟩ : RelSet.{0}) ⟶ ⟨Bool⟩) :=
  (isFHom_alg ..).mpr ⟨by decide +kernel, fun x => by
    have : "ab".toList.getLast? = some 'b' := by decide +kernel
    simp [endsB, String.toList_append, this]⟩

public theorem ends_b_not_hom :
    ¬ IsFHom (F := natF) (alg "" (· ++ "ab")) (alg false not)
      (graph endsB : (⟨String⟩ : RelSet.{0}) ⟶ ⟨Bool⟩) := by
  rw [isFHom_alg]; rintro ⟨-, h⟩; have := h "ab"; revert this; decide +kernel

public theorem eval_hom {A : Type} (f : A → A) (x : A) :
    IsFHom (F := natF) (alg (id : A → A) (fun g => f ∘ g)) (alg x f)
      (graph (fun g : A → A => g x) : (⟨A → A⟩ : RelSet.{0}) ⟶ ⟨A⟩) :=
  (isFHom_alg ..).mpr ⟨rfl, fun _ => rfl⟩

end Freyd.Alg.RelSet
