import JointRight
import ProfileNecessary

/-!
# Simultaneous classification on countable semigroups

With P the answer to Problem 6 and T the answer to Problem 2, the
individual necessary conditions, the inclusion P ⊆ T and simultaneous
emptiness are sufficient. One countable semigroup and one infinite
prescribed core work for every infinite index type. In that realization
we can insist on one deletion at each step for P and two determining
sets for T, while retaining the original infinitude requirements.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections
universe u v

section
variable {S : Type u} [Semigroup S] (Q : Type v) [Infinite Q]

theorem full_two : H Q (Set.univ : Set S) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun X h => ?_
  have a := (Nathanson.problem_two.mp h).1
  simp at a

theorem full_six : Hstar (Set.univ : Set S) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun X h => ?_
  have a := chains_indexed Nat h
  rw [full_two] at a
  exact a

theorem chain_nonempty (C : Set S) :
    (Hstar C).Nonempty ↔ (Set.univ \ C).Infinite := by
  constructor
  · rintro ⟨X,t⟩
    exact (Nathanson.problem_two.mp (chains_indexed Nat t)).1
  intro t
  refine ⟨{h | 0<h ∧ ∀ x, x∉power C h →
      ∃ n, ¬ Pack (law S).op (fun z => z ∈ C) h x n (fun z => z ∈ Cᶜ)},?_⟩
  rw [show Set.univ \ C=Cᶜ by ext; simp] at t
  exact Nathanson.problem_six.mpr ⟨Cᶜ,Set.Subset.rfl,t,fun _ => Iff.rfl⟩

theorem indexed_nonempty (C : Set S) :
    (H Q C).Nonempty ↔ (Hstar C).Nonempty := by
  constructor
  · rintro ⟨X,t⟩
    exact (chain_nonempty C).mpr (Nathanson.problem_two.mp t).1
  exact fun t => t.mono (chains_indexed Q)

end

def Conditions (P T : Set (Set Nat)) : Prop :=
  (P=∅ ∧ T=∅) ∨ ((∃ N, Base P N) ∧ (∃ M, Base T M) ∧ Internal T ∧ P ⊆ T)

def Joint (Q : Type v) (P T : Set (Set Nat)) : Prop :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S),
    Countable S ∧ Hstar C=P ∧ H Q C=T

def StrongJoint (P T : Set (Set Nat)) : Prop :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S), Countable S ∧ C.Infinite ∧
    Hstar C=P ∧ (∀ Q : Type v, ∀ [Infinite Q], H Q C=T) ∧
    (∀ X ∈ P, UnitChain C X) ∧ (T.Nonempty → Binary C=T)

theorem Setup.large_core {P T : Set (Set Nat)} (a : Setup P T) :
    (Detector.core a.rules).Infinite := by
  let f : Nat → Detector.Item a.rules :=
    fun n => .raw (.pad n) []
  have i : Function.Injective f := by
    intro m n h
    exact Detector.Token.pad.inj (Detector.Item.raw.inj h).1
  refine (Set.infinite_range_of_injective i).mono ?_
  rintro _ ⟨n,rfl⟩ v h
  cases h

theorem joint_necessary {S : Type u} [Semigroup S] [Countable S]
    (Q : Type v) [Infinite Q] (C : Set S) : Conditions (Hstar C) (H Q C) := by
  by_cases t : (H Q C).Nonempty
  · obtain ⟨g,i⟩ := needed_two Q C t
    exact .inr ⟨needed_six C ((indexed_nonempty Q C).mp t),g,i,chains_indexed Q⟩
  exact .inl ⟨Set.not_nonempty_iff_eq_empty.mp (fun w => t ((indexed_nonempty Q C).mpr w)),
    Set.not_nonempty_iff_eq_empty.mp t⟩

theorem joint_sufficient {P T : Set (Set Nat)} (p : Conditions P T) : StrongJoint.{v} P T := by
  rcases p with ⟨rfl,rfl⟩|⟨⟨N,b⟩,⟨M,c⟩,i,s⟩
  · exact ⟨Nat,inferInstance,Set.univ,inferInstance,Set.infinite_univ,full_six,
      fun Q _ => full_two Q,fun _ t => False.elim t,
      fun t => False.elim (t.ne_empty rfl)⟩
  obtain ⟨a⟩ := Setup.exists_setup b c s i
  exact ⟨Detector.Item a.rules,inferInstance,Detector.core a.rules,inferInstance,
    a.large_core,a.exact_chain,fun Q _ => a.exact_indexed Q,fun _ h => a.unit_realization h,
    fun _ => a.exact_binary⟩

theorem joint_classification (Q : Type v) [Infinite Q] (P T : Set (Set Nat)) :
    Joint Q P T ↔ Conditions P T := by
  constructor
  · rintro ⟨S,s,C,c,rfl,rfl⟩
    exact joint_necessary Q C
  intro p
  obtain ⟨S,s,C,c,_,e,g,_⟩ := joint_sufficient.{v} p
  exact ⟨S,s,C,c,e,g Q⟩

theorem upgrade {Q : Type v} [Infinite Q] {P T : Set (Set Nat)}
    (p : Joint Q P T) : StrongJoint.{v} P T :=
  joint_sufficient ((joint_classification Q _ _).mp p)

#print axioms chain_nonempty
#print axioms joint_necessary
#print axioms joint_sufficient
#print axioms joint_classification
#print axioms upgrade
end Nathanson.Profiles
