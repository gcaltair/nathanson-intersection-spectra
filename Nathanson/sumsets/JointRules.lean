import ProfileLine
import DetectorProfile

/-!
# Two trees and two auxiliary vertices

The first tree controls decreasing sequences and the second controls
general indexed families. A label of the second tree needs a wildcard
or a gate, both eventually absent in every decreasing sequence.

For a pair, the descending orientation is reserved for a global test.
The ascending orientation offers at most one of the other labels. This
also handles order 2, at which no control letter fits between two atoms.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding

structure Setup (P T : Set (Set Nat)) where
  N : Set Nat
  M : Set Nat
  small : Base P N
  big : Base T M
  sub : P ⊆ T
  top : AllPos ∈ T
  D : Diagram P N T
  E : Diagram T M T

namespace Setup
variable {P T : Set (Set Nat)} (a : Setup P T)

theorem exists_setup {N M : Set Nat} (p : Base P N) (t : Base T M)
    (s : P ⊆ T) (i : Internal T) : Nonempty (Setup P T) := by
  obtain ⟨D⟩ := diagram_exists p t s i
  obtain ⟨E⟩ := diagram_exists t t (Set.Subset.refl _) i
  exact ⟨⟨N,M,p,t,s,i.1,D,E⟩⟩

theorem lower : a.M ⊆ a.N := a.big.lower _ (a.sub a.small.least)

inductive Vertex
| left (u : a.D.nodes)
| right (u : a.E.nodes)
| gate
| wild

inductive Tag
| global
| branch (u : a.D.nodes)
| pick (u : a.E.nodes)
| split (u v : a.E.nodes)

def code : a.Vertex → Nat
| .wild => 0
| .gate => 1
| .left u => 2*num u.val+2
| .right u => 2*num u.val+3

theorem code_inj : Function.Injective a.code := by
  intro x y e
  cases x <;> cases y <;> simp [code] at e ⊢ <;>
    first | omega | exact Subtype.ext (num_injective (by omega))

def tagCode : a.Tag → (a.D.nodes ⊕ (a.E.nodes ⊕ (a.E.nodes × a.E.nodes))) ⊕ Unit
| .global => .inr ()
| .branch u => .inl (.inl u)
| .pick u => .inl (.inr (.inl u))
| .split u v => .inl (.inr (.inr (u,v)))

instance : Countable a.Vertex := a.code_inj.countable
instance : Countable a.Tag :=
  Function.Injective.countable (f:=a.tagCode) (by
    intro x y; cases x <;> cases y <;> simp [tagCode])

def Clash (x y : a.Vertex) : Prop :=
  x≠y ∧ ∀ u v, x=.left u → y=.left v → ¬ Consistent u.val v.val

def Extra (x y : a.Vertex) : Prop :=
  x≠y ∧ (x=.wild ∨ x=.gate ∨ y=.wild ∨ y=.gate)

def Contrary (u v : a.E.nodes) := num u.val<num v.val ∧ ¬ Consistent u.val v.val

def Single (n : Nat) : a.Tag → a.Vertex → Prop
| .global, _ => False
| .branch u, .left v => n+2∉a.D.stamp u.val ∧ Pre u.val v.val
| .pick u, .wild => n+2∉a.E.stamp u.val
| .split u v, .wild => n+2∉a.M ∧ a.Contrary u v
| _,_ => False

def Pair (n : Nat) : a.Tag → a.Vertex → a.Vertex → Prop
| .global,x,y => a.code y < a.code x ∧
  ((n+2∉a.N ∧ a.Clash x y) ∨ (n+2∈a.N ∧ n+2∉a.M ∧ a.Extra x y))
| .branch _,_,_ => False
| .pick u,x,y => n+2∉a.E.stamp u.val ∧ x=.gate ∧ y=.right u
| .split u v,x,y => n+2∉a.M ∧ a.Contrary u v ∧ x=.right u ∧ y=.right v

theorem ordered {n : Nat} {j : a.Tag} {x y : a.Vertex} (t : a.Pair n j x y)
    (p : j ≠ .global) : a.code x < a.code y := by
  cases j with
  | global => exact False.elim (p rfl)
  | branch => exact False.elim t
  | pick =>
    obtain ⟨_,rfl,rfl⟩ := t
    simp [code]
  | split =>
    obtain ⟨_,⟨h,_⟩,rfl,rfl⟩ := t
    simp only [code]
    omega

theorem unique (j k : a.Tag) (x y : a.Vertex) (p : a.Pair 0 j x y) (q : a.Pair 0 k x y) :
    j=k := by
  by_cases jg : j=.global
  · subst j
    by_contra u
    exact Nat.not_lt_of_ge p.1.le (a.ordered q (Ne.symm u))
  by_cases kg : k=.global
  · subst k
    exact False.elim (Nat.not_lt_of_ge q.1.le (a.ordered p jg))
  cases j <;> cases k <;> simp [Pair] at p q jg kg ⊢ <;>
    grind

def rules : Detector.Rules a.Vertex a.Tag :=
  ⟨a.Single,a.Pair,a.unique⟩

#print axioms unique
end Setup
end Nathanson.Profiles
