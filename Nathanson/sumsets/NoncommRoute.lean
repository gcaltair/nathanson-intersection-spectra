import NLight

/-!
The two illuminated sites must both be visited. We record the shortest
possible lengths of routes with one and two prescribed visits. This
gives a direct proof of the lower bound, allowing switches at either end
of a move and moves of size zero.
-/
set_option autoImplicit false
namespace UniversalCore.Light

def dist (d : ℤ) : Nat := (d.natAbs + 1) / 2

def Seen (x : Lamp) (i : ℤ) : Prop := i=x.cursor ∨ x.lights i ≠ 0

def via (i j d : ℤ) : Nat := dist i + dist (j-i) + dist (d-j)

structure Bounds (n : Nat) (x : Lamp) : Prop where
  direct : dist x.cursor ≤ n
  once : ∀ i, Seen x i → dist i + dist (x.cursor-i) ≤ n
  twice : ∀ i j, Seen x i → Seen x j →
    via i j x.cursor ≤ n ∨ via j i x.cursor ≤ n

theorem dist_step (i p d : ℤ) (l : -2 ≤ d) (u : d ≤ 2) :
    dist (p+d-i) ≤ dist (p-i)+1 := by
  unfold dist
  omega

theorem seen_step (x : Lamp) (d : ℤ) (a b : Bit) (i : ℤ)
    (s : Seen (x * leg d a b) i) (p : i ≠ x.cursor+d) : Seen x i := by
  by_cases q : i=x.cursor
  · exact .inl q
  right
  have r := s.resolve_left p
  rw [lights_mul] at r
  change (x.lights+shift x.cursor (bulb 0 a+bulb d b)) i ≠ 0 at r
  rw [shift_add,shift_bulb,shift_bulb,add_zero] at r
  simpa [bulb,p,q] using r

theorem step_bounds {x : Lamp} {n : Nat} (v : Bounds n x)
    (d : ℤ) (a b : Bit) (l : -2 ≤ d) (u : d ≤ 2) : Bounds (n+1) (x * leg d a b) := by
  have dir : dist (x.cursor+d) ≤ n+1 := by
    have t := dist_step 0 x.cursor d l u
    rw [sub_zero,sub_zero] at t
    exact Nat.le_trans t (Nat.succ_le_succ v.direct)
  have single : ∀ i, Seen (x * leg d a b) i →
      dist i + dist (x.cursor+d-i) ≤ n+1 := by
    intro i hi
    by_cases p : i=x.cursor+d
    · rw [p,sub_self,show dist 0=0 by rfl,Nat.add_zero]
      exact dir
    have h := v.once i (seen_step _ _ _ _ _ hi p)
    have := dist_step i x.cursor d l u
    omega
  refine ⟨dir,single,?_⟩
  intro i j hi hj
  change via i j (x.cursor+d) ≤ n+1 ∨ via j i (x.cursor+d) ≤ n+1
  by_cases p : i=x.cursor+d
  · right
    rw [via,p,sub_self,show dist 0=0 by rfl,Nat.add_zero]
    exact single j hj
  by_cases q : j=x.cursor+d
  · left
    rw [via,q,sub_self,show dist 0=0 by rfl,Nat.add_zero]
    exact single i hi
  have k := v.twice _ _ (seen_step _ _ _ _ _ hi p) (seen_step _ _ _ _ _ hj q)
  have t := dist_step i x.cursor d l u
  have w := dist_step j x.cursor d l u
  unfold via at k ⊢
  omega

theorem bounds {x : Lamp} {n : Nat} (p : x ∈ Ball moves n) : Bounds n x := by
  induction n generalizing x with
  | zero =>
    rw [ball_zero.mp p]
    have orig : ∀ i, Seen 1 i → i=0 := fun i s =>
      s.resolve_right (fun t => t (by rfl))
    refine ⟨Nat.le_refl _,?_,?_⟩
    · intro i u
      rw [orig i u]
      exact Nat.le_refl _
    · intro i j u v
      rw [orig i u,orig j v]
      exact .inl (Nat.le_refl _)
  | succ n ih =>
    obtain ⟨y,q,_,⟨d,l,u,a,b,rfl⟩,rfl⟩ := ball_right.mp p
    exact step_bounds (ih q) _ _ _ l u

theorem aim_gap (h : Nat) (l : 2 ≤ h) : aim h ∉ Ball moves h := by
  intro p
  have ne : (-1:ℤ) ≠ (h:ℤ)-1 := by omega
  have i : Seen (aim h) (-1) := .inr (by simp [aim,bulb,ne])
  have j : Seen (aim h) ((h:ℤ)-1) := .inr (by simp [aim,bulb,Ne.symm ne])
  have t := (bounds p).twice _ _ i j
  change via (-1) ((h:ℤ)-1) 0 ≤ h ∨ via ((h:ℤ)-1) (-1) 0 ≤ h at t
  unfold via dist at t
  omega

#print axioms aim_gap
end UniversalCore.Light
