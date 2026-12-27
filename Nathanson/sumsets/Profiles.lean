import StandardComplexity

/-!
# Families of spectra on countable semigroups

An internal approximation of a spectrum is a descending sequence drawn
from a countable part of the same family. At stage n it must already
give the right answers below n.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding MeasureTheory

def AllPos : Set Nat := {h | 0<h}

structure Base (P : Set (Set Nat)) (M : Set Nat) : Prop where
  analytic : AnalyticSet (space P)
  least : M ∈ P
  lower : ∀ X ∈ P, M ⊆ X
  valid : ∀ X ∈ P, 0 ∉ X ∧ 1 ∈ X

def Approximates (P : Set (Set Nat)) (B : Nat → Set Nat) :=
  ∀ X ∈ P, ∃ f : Nat → Nat, (∀ i j, i≤j → B (f j) ⊆ B (f i)) ∧
     (∀ n, X ⊆ B (f n)) ∧ ∀ n h, h<n → h ∈ B (f n) → h ∈ X

def Internal (P : Set (Set Nat)) :=
  AllPos ∈ P ∧ ∃ B : Nat → Set Nat, (∀ i, B i ∈ P) ∧ Approximates P B

def Pre (u v : List Nat) := u.length ≤ v.length ∧ Consistent u v

structure Diagram (P : Set (Set Nat)) (M : Set Nat) (T : Set (Set Nat)) where
  nodes : Set (List Nat)
  stamp : List Nat → Set Nat
  down : ∀ u v, Pre u v → v ∈ nodes → u ∈ nodes
  low : ∀ v ∈ nodes, M ⊆ stamp v
  mono : ∀ u v, Pre u v → v ∈ nodes → stamp v ⊆ stamp u
  internal : ∀ v ∈ nodes, stamp v ∈ T
  limit : ∀ x : Baire, (∀ n, cut x n ∈ nodes) → (⋂ n, stamp (cut x n)) ∈ P
  path : ∀ X ∈ P, ∃ x : Baire, (∀ n, cut x n ∈ nodes) ∧ (⋂ n, stamp (cut x n)) = X

end Nathanson.Profiles
