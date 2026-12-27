import OriginalFormulation

/-! Infinite variation for a two-set witness. -/
set_option autoImplicit false
namespace Nathanson.Profiles
universe u v

theorem chains_indexed {S : Type u} [Semigroup S] {C : Set S}
    (Q : Type v) [Infinite Q] : Hstar C ⊆ H Q C := by
  intro X h
  obtain ⟨A,g,p,t⟩ := six_iff.mp h
  have a : ProductIntersections.General.Realizes (law S).op
       (fun x => x ∈ C) (fun k => k ∈ X) A := ⟨fun z => (p z).symm,t⟩
  have b : ProductIntersections.General.Varies A := g.2.1
  let f := Function.invFun (Infinite.natEmbedding Q)
  have s : Function.Surjective f := Function.invFun_surjective (Infinite.natEmbedding Q).injective
  exact two_iff.mpr ⟨_,b.pull f s,a.pull f s⟩

def Binary {S : Type u} [Semigroup S] (C : Set S) : Set (Set Nat) :=
  {X | ∃ A : Bool → Set S, (⋂ i, A i)=C ∧ Spectrum A=X}

theorem binary_indexed {S : Type u} [Semigroup S] {C : Set S}
    (Q : Type v) [Infinite Q] (g : (Set.univ \ C).Infinite) : Binary C ⊆ H Q C := by
  intro X h
  obtain ⟨A,t⟩ := h
  have i : ProductIntersections.General.InfiniteType Q := infinite_iff.mpr inferInstance
  rw [show Set.univ \ C = Cᶜ by ext; simp] at g
  have d : ProductIntersections.Unbounded (fun z => z∉C) := (unbounded_iff Cᶜ).mpr g
  let b : Bool → Q := fun e => Infinite.natEmbedding Q e.toNat
  have j : Function.Injective b := (Infinite.natEmbedding Q).injective.comp
    (show Function.Injective Bool.toNat by intro x y; cases x <;> cases y <;> decide)
  exact two_iff.mpr ((((data_iff A).mp t).pull _ (Function.invFun_surjective j)).extend i d)

#print axioms chains_indexed
#print axioms binary_indexed
end Nathanson.Profiles
