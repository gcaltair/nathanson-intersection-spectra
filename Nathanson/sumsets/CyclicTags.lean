import FiniteTags
import Mathlib.Data.ZMod.Basic

/-!
# One finite cyclic factor suffices

Use the N−2 base B digits at orders 2,...,N−1. Multiplication by
B^(d−2) kills all previous labels. On the current label it reads
the top digit modulo B. Only counts up to N have to be distinguished.
-/
set_option autoImplicit false
namespace AbelianSpectra.Auxiliary.Digits
open Scalar Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] {C : Set G} {B d i j N : Nat}

abbrev K (B N : Nat) := ZMod (B^(N-2))

def label (G : Type u) [AddCommGroup G] (B N d : Nat) : G × K B N :=
  (0,((B^(N-1-d) : Nat) : K B N))

def read (G : Type u) [AddCommGroup G] (B N d : Nat) :
    (G × K B N) →+ (G × K B N) where
  toFun x := (0,B^(d-2) • x.2)
  map_zero' := Prod.ext rfl (nsmul_zero _)
  map_add' _ _ := Prod.ext (zero_add _).symm (nsmul_add _ _ _)

theorem value (G : Type u) [AddCommGroup G] (B N d i : Nat) :
    read G B N d (label G B N i) =
      (0,((B^(d-2+(N-1-i)) : Nat) : K B N)) := by
  refine Prod.ext (by rfl) ?_
  change (B^(d-2) : Nat) • ((B^(N-1-i) : Nat) : K B N) = _
  rw [nsmul_eq_mul,pow_add,Nat.cast_mul]

theorem previous (G : Type u) [AddCommGroup G] (B : Nat) (l : i<d) (t : d<N) :
    read G B N d (label G B N i) = 0 := by
  rw [value]
  refine Prod.ext (by rfl) ?_
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow B (by omega))

theorem top (p : 0<B) (n : 3≤N) (a : i<B) (b : j<B)
    (eq : i • ((B^(N-3) : Nat) : K B N)=j • ((B^(N-3) : Nat) : K B N)) :
    i=j := by
  have z : 0<B^(N-3) := Nat.pow_pos p
  have l {k : Nat} (g : k<B) : k*B^(N-3)<B^(N-2) := by
    have u := Nat.mul_lt_mul_of_pos_right g z
    rwa [←pow_succ',show N-3+1=N-2 by omega] at u
  rw [nsmul_eq_mul,nsmul_eq_mul,←Nat.cast_mul,←Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (l a),Nat.mod_eq_of_lt (l b)] at eq
  exact Nat.eq_of_mul_eq_mul_right z eq

theorem digits (C : Set G) (p : N*(N-2)<B) :
    Labels (embed G (K B N) '' C) N (label G B N) (read G B N) := by
  constructor
  · rintro d _ _ _ ⟨x,_,rfl⟩
    exact Prod.ext rfl (nsmul_zero _)
  · intro i d _ a t
    exact previous G B a t
  intro d a t i j l g
  rw [value,show d-2+(N-1-d)=N-3 by omega,←mul_nsmul] at g
  rw [Nat.mul_comm j]
  have v : N≤N*(N-2) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1≤N-2 by omega)
  have r : (d-1)*j≤N*(N-2) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact top (by omega) (by omega) (by omega) (r.trans_lt p) (congrArg Prod.snd g)

def radix (N : Nat) := N*(N-2)+1
abbrev Factor (N : Nat) := K (radix N) N

instance (N : Nat) : NeZero (radix N ^ (N-2)) :=
  ⟨(Nat.pow_pos (Nat.succ_pos _)).ne'⟩

#print axioms digits
end AbelianSpectra.Auxiliary.Digits
