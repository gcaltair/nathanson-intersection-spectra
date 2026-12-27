import NoncommRoute

/-!
A directed leg may be split into any positive number of admissible
moves once their total range suffices. For three legs we explicitly
specify both interior switches and both endpoint switches.
-/
set_option autoImplicit false
namespace UniversalCore.Light

theorem leg_split (s t : ℤ) (a b : Bit) :
    leg s a 0 * leg t 0 b = leg (s+t) a b := by
  refine Lamp.same rfl ?_
  rw [lights_mul]
  change bulb 0 a + bulb s 0 + shift s (bulb 0 0 + bulb t b) = _
  rw [bulb_zero,bulb_zero,add_zero,zero_add,shift_bulb]
  rfl

theorem leg_bound (n : Nat) (d : ℤ) (a b : Bit)
    (p : 1 ≤ n) (q : d.natAbs ≤ 2*n) : leg d a b ∈ Ball moves n := by
  induction n generalizing d a b with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact ball_one.mpr ⟨d,by omega,by omega,a,b,rfl⟩
    let t : ℤ := if d < -2 then -2 else if 2 < d then 2 else d
    have range : -2 ≤ t ∧ t ≤ 2 ∧ (d-t).natAbs ≤ 2*n := by
      dsimp [t]
      split_ifs <;> omega
    refine ball_right.mpr ⟨_,ih (d-t) a 0 (by omega) range.2.2,
      _,⟨t,range.1,range.2.1,0,b,rfl⟩,?_⟩
    rw [leg_split,sub_add_cancel]

def cost (d : ℤ) : Nat := max 1 (dist d)

theorem leg_cost (d : ℤ) (a b : Bit) : leg d a b ∈ Ball moves (cost d) := by
  apply leg_bound <;> unfold cost dist <;> omega

theorem visit (i j d : ℤ) (a b : Bit) (n : Nat)
    (t : cost i + cost (j-i) + cost (d-j) ≤ n) :
    (⟨d,bulb 0 a + bulb i 1 + bulb j 1 + bulb d b⟩ : Lamp) ∈ Ball moves n := by
  have p := ball_mul (ball_mul (leg_cost i a 1) (leg_cost (j-i) 0 1))
    (leg_cost (d-j) 0 b)
  have eq : leg i a 1 * leg (j-i) 0 1 * leg (d-j) 0 b =
      ⟨d,bulb 0 a + bulb i 1 + bulb j 1 + bulb d b⟩ := by
    apply Lamp.same
    · change i+(j-i)+(d-j)=d
      omega
    · rw [lights_mul,lights_mul]
      change bulb 0 a + bulb i 1 + shift i (bulb 0 0 + bulb (j-i) 1) +
        shift (i+(j-i)) (bulb 0 0 + bulb (d-j) b) = _
      rw [bulb_zero,zero_add,zero_add,shift_bulb,shift_bulb,
        show i+(j-i)=j by omega,show j+(d-j)=d by omega]
  rw [eq] at p
  exact pad move_unit p t

theorem aim_right (h : Nat) (l : 2 ≤ h) (c : Lamp) (m : c ∈ moves) :
    aim h * c ∈ Ball moves (h+1) := by
  obtain ⟨d,u,v,a,b,rfl⟩ := m
  have eq : aim h * leg d a b =
      ⟨d,bulb 0 a + bulb (-1) 1 + bulb ((h:ℤ)-1) 1 + bulb d b⟩ := by
    apply Lamp.same (zero_add _)
    rw [lights_mul]
    change bulb (-1) 1 + bulb ((h:ℤ)-1) 1 + shift 0 (bulb 0 a + bulb d b) =
      bulb 0 a + bulb (-1) 1 + bulb ((h:ℤ)-1) 1 + bulb d b
    rw [zero_shift]
    ac_rfl
  rw [eq]
  by_cases p : 0 ≤ d
  · apply visit
    unfold cost dist
    omega
  · rw [add_right_comm (bulb 0 a) (bulb (-1) 1)]
    apply visit
    unfold cost dist
    omega

theorem aim_left (h : Nat) (l : 2 ≤ h) (c : Lamp) (m : c ∈ moves) :
    c * aim h ∈ Ball moves (h+1) := by
  have r := inv_ball moves_symm (aim_right _ l _ (moves_symm _ m))
  rwa [mul_inv_rev,inv_inv,aim_inv] at r

theorem aim_pair (h k : Nat) (l : 2 ≤ h) (u : 2 ≤ k) :
    aim h * aim k ∈ Ball moves (h+k) := by
  have eq : aim h * aim k =
      ⟨0,bulb 0 0 + bulb ((h:ℤ)-1) 1 + bulb ((k:ℤ)-1) 1 + bulb 0 0⟩ := by
    refine Lamp.same rfl ?_
    rw [lights_mul]
    change bulb (-1) 1 + bulb ((h:ℤ)-1) 1 + shift 0 (bulb (-1) 1 + bulb ((k:ℤ)-1) 1) =
      bulb 0 0 + bulb ((h:ℤ)-1) 1 + bulb ((k:ℤ)-1) 1 + bulb 0 0
    rw [zero_shift,bulb_zero,zero_add,add_zero,add_add_add_comm,bulb_cancel,zero_add]
  rw [eq]
  apply visit
  unfold cost dist
  omega

theorem traps : Traps moves aim :=
  ⟨moves_finite,move_unit,moves_symm,aim_gap,aim_left,aim_right,aim_pair⟩

#print axioms traps
end UniversalCore.Light
