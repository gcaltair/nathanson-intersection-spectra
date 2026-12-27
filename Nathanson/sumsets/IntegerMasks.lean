import SharpHorizon

/-!
# Binary masks as kernel-checkable integer sumsets

Bit n of a natural number stands for the integer n. Negative integers
are excluded explicitly. OR of left shifts forms a sumset; AND of right
shifts tests all translates simultaneously.
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks
open Scalar Single Nathanson
variable {A : List Nat} {h k t N B n : Nat} {x : Int}

def Core (A : List Nat) := {x : Int | ∃ c ∈ A, (c:Int)=x}
def Has (t : Nat) (x : Int) : Prop := 0≤x ∧ t.testBit x.toNat

def forward : List Nat → Nat → Nat
| [],_ => 0
| a::L,r => (r <<< a) ||| forward L r

def back : List Nat → Nat → Nat
| [],r => r
| a::L,r => (r >>> a) &&& back L r

def sums (A : List Nat) : Nat → Nat
| 0 => 1
| h+1 => forward A (sums A h)

def Includes (s t : Nat) := (s &&& t) = s

theorem has_or {s : Nat} : Has (s ||| t) x ↔ Has s x ∨ Has t x := by
  simp only [Has,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem has_and {s : Nat} : Has (s &&& t) x ↔ Has s x ∧ Has t x := by
  simp only [Has,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨fun ⟨p,a,b⟩ => ⟨⟨p,a⟩,p,b⟩,fun ⟨⟨p,a⟩,_,b⟩ => ⟨p,a,b⟩⟩

theorem has_shift : Has (t <<< n) x ↔ Has t (x-(n:Int)) := by
  simp only [Has,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rw [show x.toNat-n=(x-(n:Int)).toNat by omega]
  exact ⟨fun ⟨_,_,a⟩ => ⟨by omega,a⟩,fun ⟨_,t⟩ => ⟨by omega,by omega,t⟩⟩

theorem has_back_shift : Has (t >>> n) x ↔ 0≤x ∧ Has t (x+(n:Int)) := by
  simp only [Has,Nat.testBit_shiftRight]
  apply and_congr_right
  intro g
  rw [show n+x.toNat=(x+(n:Int)).toNat by omega]
  exact ⟨fun a => ⟨by omega,a⟩,fun a => a.2⟩

theorem has_forward : Has (forward A t) x ↔ ∃ a∈A, Has t (x-(a:Int)) := by
  induction A with
  | nil => simp [forward,Has]
  | cons c l ih =>
    rw [forward,has_or,has_shift,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem has_back : Has (back A t) x ↔ Has t x ∧ ∀ a∈A, Has t (x+(a:Int)) := by
  induction A with
  | nil => simp [back]
  | cons c l ih =>
    rw [back,has_and,has_back_shift,ih,List.forall_mem_cons]
    exact ⟨fun ⟨⟨_,a⟩,p,b⟩ => ⟨p,a,b⟩,fun ⟨p,a,b⟩ => ⟨⟨p.1,a⟩,p,b⟩⟩

theorem has_one : Has 1 x ↔ x=0 := by
  rw [show (1:Nat)=2^0 by decide,Has,Nat.testBit_two_pow,decide_eq_true_eq]
  omega

theorem has_sums : Has (sums A h) x ↔ x∈Sums (Core A) h := by
  induction h generalizing x with
  | zero => rw [sums,has_one,sum_zero]
  | succ h ih =>
    rw [sums,has_forward,sum_succ]
    constructor
    · rintro ⟨a,v,p⟩
      exact ⟨_,⟨a,v,rfl⟩,_,ih.mp p,by omega⟩
    rintro ⟨_,⟨a,v,rfl⟩,b,p,rfl⟩
    exact ⟨a,v,by rw [add_sub_cancel_left]; exact ih.mpr p⟩

theorem sums_bit : (sums A h).testBit n ↔ (n:Int)∈Sums (Core A) h := by
  rw [←has_sums,Has,Int.toNat_natCast]
  exact ⟨fun t => ⟨Int.natCast_nonneg _,t⟩,And.right⟩

theorem Includes.out {s : Nat} (l : Includes s t) (p : Has s x) : Has t x := by
  have a : Has (s &&& t) x := (show s &&& t=s from l).symm ▸ p
  exact (has_and.mp a).2

def Check (A : List Nat) (h : Nat) :=
  Includes (back A (sums A (h+1))) (sums A h)

theorem recover (p : Check A h) (g : x∈Sums (Core A) (h+1))
    (a : ∀ c∈Core A, x+c∈Sums (Core A) (h+1)) : x∈Sums (Core A) h := by
  apply has_sums.mp
  apply Includes.out p
  exact has_back.mpr ⟨has_sums.mpr g,fun _ t => has_sums.mpr (a _ ⟨_,t,rfl⟩)⟩

theorem refine_cut (z : 0∈A) (q : Cutoff (Core A) 0 B) (l : 2≤N)
    (p : ∀ i : Fin B, N≤ i.val → Check A i.val) : Cutoff (Core A) 0 N := by
  refine ⟨l,Nat.zero_le _,?_⟩
  intro i v y s
  rcases lt_or_ge i B with a|a
  · have u := s 0 ⟨0,z,rfl⟩
    rw [add_zero] at u
    exact recover (p ⟨i,a⟩ v) u s
  exact q.recover i a y s

#print axioms has_sums
#print axioms recover
#print axioms refine_cut
end AbelianSpectra.Masks
