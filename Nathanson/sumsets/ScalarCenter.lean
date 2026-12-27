import ScalarIntrinsic

/-!
# Arbitrary choice of origin for a finite nonempty core
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Indexed Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
    {C : Set G} {a : G} {e N : Nat}

theorem translate [Infinite G] (Q : Type w) [Infinite Q] (s : C.Finite) (r : a∈C) :
    SumH Q C=SumH Q (Shift C (-a)) ∧ SumHstar C=SumHstar (Shift C (-a)) := by
  obtain ⟨e,m⟩ := modulus_exists G
  let B := Shift C (-a)
  have t := shift_finite s (-a)
  have z := center r
  have u : ∃ N, Cutoff B e N ∧ (0<e → Saturated B e N) := by
    by_cases p : 0<e
    · obtain ⟨N,g,q⟩ := saturation_exists m p t z
      exact ⟨N,g,fun _ => q⟩
    obtain ⟨N,g⟩ := cutoff_exists t z e
    exact ⟨N,g,fun b => (p b).elim⟩
  obtain ⟨N,c,b⟩ := u
  have c' : Cutoff (Shift B (-0)) e N := by rwa [unchanged]
  have b' : 0<e → Saturated (Shift B (-0)) e N := by rwa [unchanged]
  change SumH Q C=SumH Q B ∧ SumHstar C=SumHstar B
  constructor <;> ext X
  · rw [prefix_two Q s r m c b,prefix_two Q t z m c' b',unchanged]
  rw [prefix_six s r m c,prefix_six t z m c',unchanged]

theorem shifted (f : G →+ H) (C : Set G) (a : G) :
    Shift (f '' C) (-(f a)) = f '' (Shift C (-a)) := by
  ext y
  constructor
  · rintro ⟨x,b,t⟩
    refine ⟨x+ -a,?_,?_⟩
    · change x+ -a - -a ∈ C
      rwa [add_sub_cancel_right]
    rw [map_add,map_neg,t,sub_add_cancel]
  rintro ⟨x,g,rfl⟩
  exact ⟨x- -a,g,by rw [map_sub,map_neg]⟩

theorem arbitrary [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (s : C.Finite) (r : a∈C) (t : Cutoff (Shift C (-a)) 0 N) (X : Set Nat) :
    (X∈SumH Q C ↔ InitialTail (fun h => h∈X) N ∧ IndexTest (Shift C (-a)) e N (X∩upto N)) ∧
    (X∈SumHstar C ↔ InitialTail (fun h => h∈X) N ∧ ChainTest (Shift C (-a)) e N (X∩upto N)) := by
  rw [(translate Q s r).1,(translate Q s r).2]
  exact intrinsic Q m (shift_finite s _) (center r) t X

#print axioms translate
#print axioms arbitrary
end AbelianSpectra.Scalar
