import ProfileCorollaries

/-!
# Failure of finite union and intersection closure

The same four-element family is obtained under both sets of index
conditions. The union and intersection of its middle two members are
both omitted.
-/
set_option autoImplicit false
namespace Nathanson.Profiles.Four
universe v

def A : Set Nat := {1,2,3}
def B : Set Nat := {1,2,4}
def K : Set (Set Nat) := {{1}, A, B, AllPos}

theorem legal : K ⊆ Legal := by
  intro X h
  simp [K] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [Legal,A,B,AllPos]

theorem model : Restricted.{v} K K := by
  have p : K.Countable := by simp [K]
  have q : ({1} : Set Nat) ∈ K := by simp [K]
  have l : ∀ Y∈K, ({1} : Set Nat) ⊆ Y :=
    fun _ h => Set.singleton_subset_iff.mpr (legal h).2
  exact countable_model p p Set.Subset.rfl legal (by simp [K]) q l q l

theorem omitted (X : Set Nat) (t : 2∈X) (s : 3∈X ↔ 4∈X) (f : 5∉X) : X∉K := by
  intro u
  simp [K] at u
  rcases u with rfl|rfl|rfl|rfl <;> simp [A,B,AllPos] at t s f

theorem nonclosure :
    Restricted.{v} K K ∧ A∈K ∧ B∈K ∧ A∩B∉K ∧ A∪B∉K := by
  refine ⟨model,by simp [K],by simp [K],?_,?_⟩ <;>
    apply omitted <;> simp [A,B]

#print axioms nonclosure
end Nathanson.Profiles.Four
