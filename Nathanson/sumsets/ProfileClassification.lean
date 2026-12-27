import JointClassification

/-!
# Which whole families can occur?

The equivalences classify the range of the two operators as the countable
semigroup and the prescribed intersection vary. The reverse direction uses
one pair for all target spectra. In the indexed case that pair works for
every infinite index type and produces the very same family by chains.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding
universe v

def ByChains (P : Set (Set Nat)) :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S), Countable S ∧ Hstar C=P

def ByIndex (Q : Type v) (P : Set (Set Nat)) :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S), Countable S ∧ H Q C=P

def Together (P : Set (Set Nat)) :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S), Countable S ∧ Hstar C=P ∧
    ∀ (Q : Type v) [Infinite Q], H Q C=P

/-- The full family of individually legal spectra. -/
def Legal : Set (Set Nat) := {X | 0∉X ∧ 1∈X}

theorem legal_base : Base Legal {1} := by
  have c : IsClosed (space Legal) := by
    have e : space Legal = {x : Cantor | x 0=false} ∩ {x : Cantor | x 1=true} := by
      ext x
      simp [space,Legal]
    rw [e]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const)
  have a := (c.preimage binary_continuous).analyticSet.image_of_continuous binary_continuous
  rw [Set.image_preimage_eq _ binary_surj] at a
  exact ⟨a,⟨by simp,rfl⟩,fun _ h => Set.singleton_subset_iff.mpr h.2,fun _ h => h⟩

theorem legal_internal : Internal Legal := by
  refine ⟨⟨Nat.lt_irrefl _,Nat.zero_lt_one⟩,TreeCode.finiteStage,?_,
    TreeCode.finiteStage_approximates legal_base⟩
  exact fun _ => ⟨fun h => Nat.lt_irrefl _ h.1,Nat.zero_lt_one,fun g => False.elim (g rfl)⟩

theorem with_unrestricted_all {P : Set (Set Nat)} {N : Set Nat}
    (b : Base P N) : StrongJoint.{v} P Legal :=
  joint_sufficient (.inr ⟨⟨_,b⟩,⟨_,legal_base⟩,legal_internal,fun _ f => b.valid _ f⟩)

theorem class_six (P : Set (Set Nat)) :
    ByChains P ↔ P=∅ ∨ ∃ M, Base P M := by
  constructor
  · rintro ⟨S,s,C,h,rfl⟩
    exact or_iff_not_imp_left.mpr fun g => needed_six C (Set.ne_empty_iff_nonempty.mp g)
  rintro (rfl|⟨M,b⟩)
  · exact ⟨Nat,inferInstance,Set.univ,inferInstance,full_six⟩
  obtain ⟨S,s,C,i,_,e,_⟩ := with_unrestricted_all.{0} b
  exact ⟨S,s,C,i,e⟩

theorem simultaneous {P : Set (Set Nat)}
    (a : P=∅ ∨ ((∃ M, Base P M) ∧ Internal P)) : Together.{v} P := by
  have t : Conditions P P := by
    rcases a with rfl|⟨b,i⟩
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨b,b,i,Set.Subset.rfl⟩
  obtain ⟨S,s,C,h,_,e,g,_⟩ := joint_sufficient.{v} t
  exact ⟨S,s,C,h,e,g⟩

theorem class_two (Q : Type v) [Infinite Q] (P : Set (Set Nat)) :
    ByIndex Q P ↔ P=∅ ∨ ((∃ M, Base P M) ∧ Internal P) := by
  constructor
  · rintro ⟨S,s,C,h,rfl⟩
    exact or_iff_not_imp_left.mpr fun g => needed_two Q C (Set.ne_empty_iff_nonempty.mp g)
  intro a
  obtain ⟨S,s,C,h,_,e⟩ := simultaneous.{v} a
  exact ⟨S,s,C,h,e Q⟩

theorem class_equiv (Q : Type v) [Infinite Q] (P : Set (Set Nat)) :
    ByIndex Q P ↔ ByChains P ∧ (P.Nonempty → Internal P) := by
  rw [class_two, class_six]
  by_cases u : P.Nonempty
  · simp [u, u.ne_empty]
  simp [Set.not_nonempty_iff_eq_empty.mp u]

#print axioms with_unrestricted_all
#print axioms class_six
#print axioms simultaneous
#print axioms class_two
#print axioms class_equiv
end Nathanson.Profiles
