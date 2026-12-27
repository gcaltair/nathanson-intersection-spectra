import IntegerFill

/-!
The mixed sumsets have large gaps even though their rows are infinite.
A protected window allows a fresh packet to be inserted in any additive
subtable of the mixed sums.
-/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections

def Protect (s : Stage) (T : Gen) :=
  ∀ h x, h ≤ s.K → x.natAbs ≤ s.K → T h x → Mix s.C s.D h x

def Gap (s : Stage) (N d : Nat) (y : Int) :=
  ∃ M, ∀ T : Gen, Protect s T → Compatible T →
    ¬ T 1 M ∧ ∀ i j z w, i+j ≤ N → (z+w).natAbs ≤ N →
      Fold (fun b => T 1 b ∨ Block d y M b) i z → T j w →
      (d+1 ≤ i+j → T (d+1) y) → T (i+j) (z+w)

theorem reserve (s : Stage) (N d : Nat) (y : Int) : ∃ u, Ext s u ∧ Gap u N d y := by
  let B := s.B+N
  let M : Int := ↑(B+N*B+N*y.natAbs+1)
  let A := M.natAbs+(y-d*M).natAbs
  let K := s.K+N+N*A+M.natAbs+1
  let u : Stage := {s with K:=K}
  have big : B+N*B+N*y.natAbs < M.natAbs := by unfold M; rw [Int.natAbs_natCast]; omega
  have small : s.B+N = B := rfl
  have k : u.K = s.K+N+N*A+M.natAbs+1 := rfl
  refine ⟨u,⟨fun _ => id,fun _ => id,by omega,fun _ _ => id⟩,M,?_⟩
  intro T protect add
  constructor
  · intro f
    obtain ⟨L,e⟩ := protect 1 M (by omega) (by omega) f
    have b := s.cap.bound e
    rw [Nat.one_mul] at b
    omega
  · intro i j z w bh bz f tw goal
    obtain ⟨m,l,t,x,ei,ez,ft,fx⟩ :=
      f.partition (P := T 1) (Q := Block d y M) (fun _ e => e)
    have bl (a : Int) (b : Block d y M a) : a.natAbs ≤ A := by
      unfold A
      rcases b with rfl|rfl <;> omega
    have hi := Nat.le_trans (fx.abs_le bl) (Nat.mul_le_mul_right A (show l ≤ N by omega))
    have bt : (t+w).natAbs ≤ N*B := by
      have fin : (t+w).natAbs ≤ u.K := by
        rw [show t+w=z+w-x by omega]
        have := Int.natAbs_sub_le (z+w) x
        omega
      obtain ⟨L,e⟩ := protect (m+j) (t+w) (by omega) fin (add.plus _ _ _ _ (add.fold ft) tw)
      exact Nat.le_trans (s.cap.bound e) (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨a,b,el,ex⟩ := block_counts fx
    have eq : z+w = t+w + a*M + b*(y-d*M) := by omega
    obtain ⟨e₁,e₂⟩ := balance big bt (by omega) (by omega) eq
    have e₃ : i+j = m+j+b*(d+1) := by rw [Nat.mul_succ]; omega
    rw [e₃,e₂]
    have tt := add.plus _ _ _ _ (add.fold ft) tw
    by_cases hv : 0 < b
    · have enough := Nat.le_mul_of_pos_left (d+1) hv
      exact add.plus _ _ _ _ tt (add.scale (goal (by omega)) b)
    · have zero : b = 0 := by omega
      simpa [zero] using tt

def Openings (T : Gen) := ∀ N d y, (d+1 ≤ N → T (d+1) y) →
    ∃ M, ¬ T 1 M ∧ Preserves T N (fun z => T 1 z ∨ Block d y M z)

theorem rule_of_openings {T : Gen} (a : Compatible T) (o : Openings T) : LocalRule T := by
  refine ⟨a.base,?_⟩
  intro N h z t
  by_cases many : 2 ≤ h
  · cases h with
    | zero => omega
    | succ d =>
      obtain ⟨M,out,safe⟩ := o N d z (fun _ => t)
      obtain ⟨L,len,mL,sum⟩ := Block.fold d z M
      refine ⟨L,M,len,sum,out,safe.mono ?_⟩
      rintro x (e | e)
      · exact .inr (.inl e)
      · exact .inr (mL x e)
  · obtain ⟨M,out,safe⟩ := o N N 0 (fun small => by omega)
    have r : Fold (T 1) h z := by
      by_cases one : h = 1
      · subst h
        exact Fold.one.mpr t
      · have zero : h = 0 := by omega
        subst h
        exact Fold.zero_iff.mpr ((a.base z).mp t)
    obtain ⟨L,len,mL,sum⟩ := r
    refine ⟨L,M,len,sum,out,safe.mono ?_⟩
    rintro x (e | e)
    · exact .inr (.inl e)
    · exact .inl (mL x e)

#print axioms reserve
#print axioms rule_of_openings
end IntegerEncoding
