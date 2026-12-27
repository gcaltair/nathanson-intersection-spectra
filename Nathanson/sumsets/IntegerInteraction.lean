import IntegerForcing

/-!
# A finite integer core with neither union nor intersection closure

The same missing spectrum is a union of two attainable ones and an
intersection of two others. This happens even when we restrict to
cofinite spectra, or instead to finite spectra. The test is independent
of the size of the infinite index type.
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks.Interaction
open Defects Nathanson Scalar
universe v
variable {Q : Type v} {T : Q → Set Int} {X : Set Nat}

def letters := [0,23,33,42,48,65,84,87,110,117,129]
def C := Core letters

theorem two : Includes (options letters 2 2) (sums letters 2 ||| 2^123) := by
  unfold Includes
  decide +kernel

theorem three : Includes (options letters 3 1) (sums letters 3 ||| 2^238) := by
  unfold Includes
  decide +kernel

theorem interaction (r : (⋂ q,T q)=C) (s : SumSpectrum T=X) (v : 4∈X) (w : 5∈X) :
    2∈X ∨ 3∈X := by
  by_contra b
  have p := force (by decide) r s (by decide) (fun a => b (.inl a)) v two
  have q := force (by decide) r s (by decide) (fun a => b (.inr a)) v three
  exact impossible r s p q w (by decide +kernel)

theorem positive (Q : Type v) [Infinite Q] :
    Both Q C (excluded {2}) ∧ Both Q C (excluded {3}) ∧
    Both Q C (excluded {2,3,4}) ∧ Both Q C (excluded {2,3,5}) := by
  have z : 0∈letters := by decide
  refine ⟨certify Q z (L:=[(2,123)]) (by decide +kernel) ?_,
    certify Q z (L:=[(3,238)]) (by decide +kernel) ?_,
    certify Q z (L:=[(2,123),(3,142),(4,157),(4,190)]) (by decide +kernel) ?_,
    certify Q z (L:=[(2,123),(3,238),(5,361)]) (by decide +kernel) ?_⟩
  all_goals simp

theorem forbidden (Q : Type v) (x : 2∉X) (y : 3∉X) (v : 4∈X) (w : 5∈X) :
    X∉SumH Q C ∧ X∉SumHstar C := by
  constructor <;> rintro ⟨A,_,a,b⟩ <;> exact (interaction a b v w).elim x y

def Counter (P : Set (Set Nat)) (W : Set Nat) (S : Set Nat → Prop) :=
  W∉P ∧ S W ∧ ∃ U∈P, ∃ V∈P, ∃ J∈P, ∃ K∈P,
    S U ∧ S V ∧ S J ∧ S K ∧ U∩V=W ∧ J∪K=W

theorem counter (Q : Type v) [Infinite Q]
    (P : Set (Set Nat)) (eq : P=SumH Q C ∨ P=SumHstar C) :
    Counter P (excluded {2,3}) (fun Y => Yᶜ.Finite) ∧ Counter P {1,4,5} Set.Finite := by
  have get {Y} (p : Both Q C Y) : Y∈P := by
    rcases eq with rfl|rfl
    · exact p.1
    exact p.2
  have no {Y} (p : Y∉SumH Q C ∧ Y∉SumHstar C) : Y∉P := by
    rcases eq with rfl|rfl
    · exact p.1
    exact p.2
  have co {F : Set Nat} (f : F.Finite) : (excluded F)ᶜ.Finite := by
    apply (f.insert 0).subset
    intro i b
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact .inl rfl
    exact .inr (Classical.byContradiction fun t => b ⟨p,t⟩)
  have tr {F : Set Nat} (p : Both Q C (excluded F)) : (excluded F ∩ upto 5)∈P :=
    get (Both.shorten p (by decide) (show 1≤5 by decide))
  have small (F : Set Nat) : (excluded F ∩ upto 5).Finite :=
    (upto_fin _).subset Set.inter_subset_right
  obtain ⟨a,b,c,d⟩ := positive Q
  constructor
  · refine ⟨no (forbidden Q ?_ ?_ ?_ ?_),co (by simp),_,get a,_,get b,_,get c,_,get d,
      co (by simp),co (by simp),co (by simp),co (by simp),?_,?_⟩
    all_goals first | (solve | simp [excluded]) | (ext n; simp [excluded]; omega)
  refine ⟨no (forbidden Q ?_ ?_ ?_ ?_),by simp,_,tr a,_,tr b,_,tr c,_,tr d,
    small _,small _,small _,small _,?_,?_⟩
  all_goals first | (solve | simp) | (ext n; simp [excluded,upto]; omega)

#print axioms interaction
#print axioms positive
#print axioms counter
end AbelianSpectra.Masks.Interaction
