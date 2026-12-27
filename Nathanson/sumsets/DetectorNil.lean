import DetectorProfile
import Mathlib.Data.Set.Card

/-!
# Local nilpotence and ideals

When no pair has equal endpoints, every repeated factor kills the whole
product. In particular any product of more than m elements taken from a
fixed m-element set is zero. All twofold products lie in the core.
-/
set_option autoImplicit false
namespace Nathanson
open ProductIntersections

def RepetitionZero {S : Type} [Semigroup S] (z : S) : Prop :=
  (∀ x, x*z=z ∧ z*x=z) ∧
  ∀ (L : List S) (y : S), Value (law S).op L y → ¬L.Nodup → y=z

theorem long_is_zero {S : Type} [Semigroup S] {z y : S} (p : RepetitionZero z)
    {A : Set S} (f : A.Finite) {h : Nat} (l : A.ncard<h) (t : y∈power A h) : y=z := by
  classical
  obtain ⟨L,m,d,w⟩ := (as_power _ _ _).mp t
  refine p.2 L y d ?_
  intro n
  have g : L.toFinset ⊆ f.toFinset := by
    intro x i
    exact f.mem_toFinset.mpr (w x (List.mem_toFinset.mp i))
  have a := Finset.card_le_card g
  rw [List.toFinset_card_of_nodup n,m,←Set.ncard_eq_toFinset_card A f] at a
  exact Nat.not_le_of_gt l a

theorem repetition_laws {S : Type} [Semigroup S] {z : S} (p : RepetitionZero z)
    (x y : S) : x*x=z ∧ x*y*x=z := by
  exact ⟨p.2 [x,x] _ ⟨_,_,rfl,rfl⟩ (by simp),
    p.2 [x,y,x] _ ⟨_,_,rfl,rfl⟩ (by simp)⟩

namespace Detector
open Item Token
variable {V J : Type} {r : Rules V J}

def Distinct (r : Rules V J) := ∀ n j v w, r.pair n j v w → v≠w

theorem filler_nodup (n : Nat) : (filler (V:=V) (J:=J) n).Nodup :=
  (List.nodup_map_iff (by intro i j e; exact Token.pad.inj e)).mpr List.nodup_range

theorem Term.nodup {L : List (Token V J)} {k : Nat × J} (t : Term r L k)
    (d : Distinct r) : L.Nodup := by
  cases t with
  | single =>
    simp only [List.nodup_cons,filler_nodup]
    simp [filler]
  | two h => simp [d _ _ _ _ h]
  | more h =>
    simp only [List.nodup_cons,List.nodup_append,filler_nodup]
    simp [filler,d _ _ _ _ h]
  | backup =>
    simp only [List.nodup_cons,filler_nodup]
    simp [filler]

theorem Valid.nodup {L : List (Token V J)} (t : Valid r L) (d : Distinct r) : L.Nodup := by
  obtain ⟨P,Q,_,p⟩ := t
  exact (p.nodup d).sublist
    ((List.sublist_append_right P L).trans (List.sublist_append_left _ Q))

def lead : Item r → Token V J
| .raw a _ => a
| _ => .pad 0

theorem trace (x : Item r) (R : List (Item r)) (p : R≠[])
    (h : R.foldl (·*·) x ≠ dead) :
    ∃ W, norm r W = R.foldl (·*·) x ∧ ((x::R).map lead).Sublist W := by
  induction R using List.reverseRecOn with
  | nil => exact False.elim (p rfl)
  | append_singleton R y ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at h ⊢
    obtain ⟨⟨a,L,e⟩,b,T,rfl⟩ := nonzero h
    rw [e]
    refine ⟨(a::L)++(b::T),rfl,?_⟩
    rw [←List.cons_append,List.map_append]
    apply List.Sublist.append
    · by_cases s : R=[]
      · subst R
        change x=raw a L at e
        subst x
        exact List.singleton_sublist.mpr (by simp [lead])
      obtain ⟨U,c,t⟩ := ih s (by simp [e])
      rw [norm_raw (c.trans e)] at t
      exact t
    exact List.singleton_sublist.mpr (by simp [lead])

theorem repeated (d : Distinct r) : RepetitionZero (dead : Item r) := by
  refine ⟨fun x => ⟨right_dead x,rfl⟩,?_⟩
  rintro _ _ ⟨x,R,rfl,rfl⟩ g
  by_contra h
  have p : R≠[] := by rintro rfl; exact g (by simp)
  obtain ⟨W,e,m⟩ := trace x R p h
  exact g (List.Nodup.of_map lead (((norm_valid (by rwa [e])).nodup d).sublist m))

theorem all_products (x y : Item r) : x*y ∈ core r := by
  intro v d
  have nd : x*y ≠ dead := by simp [d]
  obtain ⟨⟨a,L,rfl⟩,b,W,rfl⟩ := nonzero nd
  have h : (a::L)++(b::W)=[atom v] := norm_raw d
  have l := congrArg List.length h
  simp at l

#print axioms repeated
#print axioms all_products
#print axioms long_is_zero
end Detector
end Nathanson
