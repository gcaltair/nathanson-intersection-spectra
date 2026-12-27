import JointClassification
import DetectorNil

/-!
# A restricted form of the joint theorem

The very same classification for nonempty families is obtained on
semigroups in which repetitions kill every product. All supersets
of the prescribed core are two-sided ideals. A *fixed* single-element
extension of the core suffices as the first member of every pair.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open Detector Detector.Item
universe v

def FixedFirst {S : Type} [Semigroup S] (C : Set S) (w : S) : Set (Set Nat) :=
  {X | ∃ A : Bool → Set S, A false=insert w C ∧ (⋂ i, A i)=C ∧ Spectrum A=X}

theorem ideals {S : Type} [Semigroup S] {C : Set S} (p : ∀ x y : S, x*y∈C)
    {B : Set S} (h : C ⊆ B) (x : S) {y : S} (_ : y∈B) : x*y∈B ∧ y*x∈B :=
  ⟨h (p _ _),h (p _ _)⟩

def Restricted (P T : Set (Set Nat)) : Prop :=
  ∃ (S : Type) (_s : Semigroup S) (C : Set S) (z w : S), Countable S ∧
    C.Infinite ∧ (Set.univ \ C).Infinite ∧ (∀ x y : S, x*y∈C) ∧ RepetitionZero z ∧
    Hstar C=P ∧ (∀ X∈P, UnitChain C X) ∧
    (∀ Q : Type v, ∀ [Infinite Q], H Q C=T) ∧ w∉C ∧ FixedFirst C w=T

variable {P T : Set (Set Nat)}
namespace Setup
variable (a : Setup P T)

theorem distinct : Distinct a.rules := by
  intro n j v w t
  by_cases e : j=.global
  · subst j
    intro k
    exact Nat.ne_of_lt t.1 (congrArg _ k.symm)
  exact fun k => Nat.ne_of_lt (a.ordered t e) (congrArg _ k)

def first : Item a.rules := raw (.atom .wild) []

theorem exact_first : FixedFirst (core a.rules) a.first=T := by
  apply Set.Subset.antisymm
  · rintro X ⟨A,_,p⟩
    rw [←a.exact_binary]
    exact ⟨A,p⟩
  intro X h
  obtain ⟨z,g⟩ := a.double_realization h
  refine ⟨_,?_,a.double_core z,g⟩
  ext x
  change (x ∈ core a.rules ∨ ∃ v ∈ ({Vertex.wild} : Set a.Vertex), x=raw (.atom v) []) ↔ _
  simp [first,or_comm]

theorem restrict (a : Setup P T) : Restricted.{v} P T :=
  ⟨Item a.rules,inferInstance,core a.rules,dead,a.first,inferInstance,
   a.large_core,a.many_outside,all_products,repeated a.distinct,
   a.exact_chain,fun _ t => a.unit_realization t,fun Q _ => a.exact_indexed Q,
   no_atom _ _,a.exact_first⟩
end Setup

theorem restricted_iff :
    Restricted.{v} P T ↔ (∃ N, Base P N) ∧ (∃ M, Base T M) ∧ Internal T ∧ P ⊆ T := by
  constructor
  · rintro ⟨S,s,C,z,w,c,_,g,_,_,rfl,_,e,_⟩
    let Q := ULift.{v} Nat
    rw [←e Q]
    have p := (chain_nonempty C).mpr g
    have q := needed_two Q C ((indexed_nonempty Q C).mpr p)
    exact ⟨needed_six C p,q.1,q.2,chains_indexed Q⟩
  rintro ⟨⟨_,p⟩,⟨_,q⟩,i,s⟩
  obtain ⟨a⟩ := Setup.exists_setup p q s i
  exact a.restrict

#print axioms Setup.exact_first
#print axioms restricted_iff
end Nathanson.Profiles
