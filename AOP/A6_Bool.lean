/-
  The datatype `Bool ::= true ∣ false` in `Rel(Set)` (Bird & de Moor §2.6): the base functor
  `F(X) = 1 + 1` is CONSTANT, so `α = [true,false] : 1 + 1 → Bool` is an initial algebra by
  being an iso, and the fold `⦇[c,d]⦈` is `α° [c,d]` — the conditional `if`.
-/
module

public import AOP.A5_6_ListCombinators

namespace Freyd.Alg.RelSet.BoolT

open Freyd Freyd.Alg.RelSet.ListRel

/-- The base functor of `Bool`: the constant `X ↦ 1 + 1`. -/
@[expose] public def F : Relator RelSet.{0} RelSet.{0} := Relator.const ⟨Unit ⊕ Unit⟩

/-- The constructor map `α = [true,false] : 1 + 1 → Bool`. -/
@[expose] public def con : Unit ⊕ Unit → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- The inverse of `α`, sending `true` to the left summand and `false` to the right. -/
@[expose] public def inv : Bool → Unit ⊕ Unit
  | true => Sum.inl ()
  | false => Sum.inr ()

theorem inv_con : ∀ x, inv (con x) = x
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem con_inv : ∀ b, con (inv b) = b
  | true => rfl
  | false => rfl

/-- `Bool` is the initial algebra of the constant functor `1 + 1`, with `α = graph con`. -/
@[expose, instance] public def initial : InitialAlgebra F where
  t := ⟨Bool⟩
  α := graph con
  α_map := graph_map con
  cata f _ := graph inv ≫ f
  cata_map _ hf := map_comp (graph_map inv) hf
  cata_comm f _ := by
    show graph con ≫ graph inv ≫ f = 𝟙 _ ≫ f
    rw [← Cat.assoc, graph_comp, Cat.id_comp]
    simp only [inv_con]
    rw [graph_id]; exact Cat.id_comp f
  cata_unique f _ h _ hc := by
    have hc' : graph con ≫ h = f := hc.trans (Cat.id_comp f)
    calc h = 𝟙 _ ≫ h := (Cat.id_comp h).symm
      _ = (graph inv ≫ graph con) ≫ h := by
          rw [graph_comp]; simp only [con_inv]; rw [graph_id]
      _ = graph inv ≫ f := by rw [Cat.assoc, hc']

/-- `⦇[c,d]⦈ = if`: the fold of the copairing `[c,d] : 1 + 1 → C` sends `true` to `c` and
    `false` to `d`. -/
public theorem cond_cata {C : RelSet.{0}} (c d : C.carrier) :
    (graph (fun b : Bool => _root_.cond b c d) : (⟨Bool⟩ : RelSet.{0}) ⟶ C)
      = relCata (F := F) (junc (sumCop (⟨Unit⟩ : RelSet.{0}) ⟨Unit⟩)
          (graph fun _ => c) (graph fun _ => d) : Alg F C) := by
  refine (relCata_UP initial _ _).mp ?_
  show graph con ≫ graph _ = 𝟙 _ ≫ _
  rw [Cat.id_comp, graph_comp_left]
  refine hom_ext fun x r => ?_
  rcases x with ⟨⟩ | ⟨⟩
  · exact (junc_sum_inl (graph fun _ => c) (graph fun _ => d) () r).symm
  · exact (junc_sum_inr (graph fun _ => c) (graph fun _ => d) () r).symm

end Freyd.Alg.RelSet.BoolT
