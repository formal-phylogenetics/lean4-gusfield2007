module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Basic
public import Phylogenetics.ForMathlib.Logic.Relation

/-!
# Relations along which a function increases

On a finite type, an acyclic relation has a function that increases along it; a rank that increases along the arcs of a multigraph makes their relation acyclic; and adding one arc that closes no cycle keeps a relation acyclic. That a function increasing along a relation increases along its paths, so that the relation is acyclic, is `Relation.TransGen.lt_of_forall_lt` and `Relation.not_transGen_self_of_forall_lt` of lean4-phylogenetics (`Phylogenetics.ForMathlib.Logic.Relation`).
-/

@[expose] public section

open scoped Classical

namespace Relation

/-- A strictly increasing rank exists on a finite acyclic relation. -/
theorem exists_forall_lt_of_not_transGen_self {α : Type*} [Finite α] (r : α → α → Prop) (hr : ∀ a, ¬ Relation.TransGen r a a) :
    ∃ f : α → ℕ, ∀ a b, r a b → f a < f b := by
  refine ⟨fun b => {u | Relation.TransGen r u b}.ncard, fun a b hab => Set.ncard_lt_ncard ?_ (Set.toFinite _)⟩
  refine ⟨fun u hu => Relation.TransGen.tail hu hab, fun h => ?_⟩
  exact hr a (h (Relation.TransGen.single hab))

/-- A rank that increases along the arcs `src e → tgt e` makes the relation of the arcs acyclic. -/
theorem not_transGen_arc_self_of_rank {V : Type*} {E : Type*} {src tgt : E → V} (f : V → ℕ) (h : ∀ e, f (src e) < f (tgt e)) (v : V) :
    ¬ Relation.TransGen (fun a b => ∃ e, src e = a ∧ tgt e = b) v v :=
  not_transGen_self_of_forall_lt f (by rintro a b ⟨e, rfl, rfl⟩; exact h e) v

/-- A relation with one more pair `(y, x)` is acyclic if `r` is and `x` doesn't reach `y`. -/
theorem not_transGen_self_of_le_or_eq {α : Type*} {r r' : α → α → Prop} {y x : α} (hr : ∀ a, ¬ Relation.TransGen r a a)
    (hle : ∀ a b, r' a b → r a b ∨ (a = y ∧ b = x)) (hxy : ¬ Relation.ReflTransGen r x y) (a : α) :
    ¬ Relation.TransGen r' a a := by
  have key : ∀ a b, Relation.TransGen r' a b →
      Relation.TransGen r a b ∨ (Relation.ReflTransGen r x b ∧ Relation.ReflTransGen r a y) := by
    intro a b h
    induction h with
    | single hab =>
      rcases hle _ _ hab with h | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single h)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      rcases hle _ _ hbc with h | ⟨rfl, rfl⟩
      · rcases ih with ih | ⟨ih₁, ih₂⟩
        · exact Or.inl (ih.tail h)
        · exact Or.inr ⟨ih₁.tail h, ih₂⟩
      · rcases ih with ih | ⟨ih₁, ih₂⟩
        · exact Or.inr ⟨Relation.ReflTransGen.refl, ih.to_reflTransGen⟩
        · exact absurd ih₁ hxy
  intro h
  rcases key a a h with h | ⟨h₁, h₂⟩
  · exact hr a h
  · exact hxy (h₁.trans h₂)

end Relation
