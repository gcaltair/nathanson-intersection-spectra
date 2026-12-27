import StripSpectra
import SingleFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

/-!
# An eight-point core with interacting missing orders

The integer cube C = {0,1} + {0,M} + {0,N} has complete sumsets from T+1 on.
The point Z is missing modulo N at order T. We will show that it obstructs
the simultaneous occurrence of two separate, individually possible defects.
-/
set_option autoImplicit false
namespace AbelianSpectra.Cube
open Scalar Nathanson
variable {d h : Nat} {x : Int}

def M (d : Nat) : Int := 2*(d:Int)+3
def N (d : Nat) : Int := ((d:Int)+1)*M d+(d:Int)+3
def D (d : Nat) : Int := M d+1+N d
def T (d : Nat) : Nat := 2*d+1

def U (d : Nat) : Int := ((d:Int)+1)*M d
def V (d : Nat) : Int := N d-1
def Z (d : Nat) : Int := U d-1

def Box (d h : Nat) : Set Int :=
  {x | ∃ i j k : Int, 0 ≤ i ∧ i ≤ (h:Int) ∧ 0 ≤ j ∧ j ≤ (h:Int) ∧ 0 ≤ k ∧ k ≤ (h:Int) ∧
      i*M d+j+k*N d=x}

def core (d : Nat) := Box d 1
def vertices (d : Nat) : Finset Int := {0,1,M d,M d+1,N d,N d+1,M d+N d,D d}

theorem m_pos (d : Nat) : 1 < M d := by unfold M; omega

theorem layers (d : Nat) : M d+1 < N d := by
  have a := mul_le_mul_of_nonneg_right (show (1:Int) ≤ (d:Int)+1 by omega)
    (show 0 ≤ M d by have := m_pos d; omega)
  rw [one_mul] at a
  unfold N
  omega

theorem n_pos (d : Nat) : 1 < N d := by
  have := m_pos d
  have := layers d
  omega

theorem diameter (d : Nat) : 1 < D d := by
  have := m_pos d
  have := n_pos d
  unfold D
  omega

theorem vertices_card (d : Nat) : (vertices d).card = 8 := by
  have := m_pos d
  have := layers d
  unfold vertices D
  repeat' rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega)]
  rw [Finset.card_singleton]

theorem vertices_eq (d : Nat) : (vertices d : Set Int) = core d := by
  ext y
  simp only [vertices,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,D]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨0,1,0,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨1,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨1,1,0,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨0,0,1,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨0,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨1,0,1,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    · exact ⟨1,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
  rintro ⟨i,j,k,a,b,c,e,f,g,rfl⟩
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;>
    rcases show j=0 ∨ j=1 by omega with rfl|rfl <;>
    rcases show k=0 ∨ k=1 by omega with rfl|rfl <;>
    simp only [zero_mul,one_mul,or_true] <;> omega

theorem finite (d : Nat) : (core d).Finite := by
  rw [←vertices_eq]
  exact Finset.finite_toSet _

theorem box : x∈Sums (core d) h ↔ x∈Box d h := by
  induction h generalizing x with
  | zero =>
    rw [sum_zero]
    constructor
    · rintro rfl
      exact ⟨0,0,0,by decide,by decide,by decide,by decide,by decide,by decide,by ring⟩
    rintro ⟨i,j,k,a,b,c,e,f,g,rfl⟩
    rw [show i=0 by omega,show j=0 by omega,show k=0 by omega]
    ring
  | succ h ih =>
    rw [sum_succ]
    constructor
    · rintro ⟨_,⟨i,j,k,ai,bi,aj,bj,ak,bk,rfl⟩,_,u,rfl⟩
      obtain ⟨p,q,r,ap,bp,aq,bq,ar,br,rfl⟩ := ih.mp u
      exact ⟨i+p,j+q,k+r,by omega,by omega,by omega,by omega,by omega,by omega,by ring⟩
    rintro ⟨i,j,k,ai,bi,aj,bj,ak,bk,rfl⟩
    let a := min i 1
    let b := min j 1
    let c := min k 1
    refine ⟨_,⟨a,b,c,?_,?_,?_,?_,?_,?_,rfl⟩,_,
      ih.mpr ⟨i-a,j-b,k-c,?_,?_,?_,?_,?_,?_,rfl⟩,by ring⟩ <;>
      simp only [a,b,c] <;> omega

theorem zero_mem (d h : Nat) : (0:Int)∈Sums (core d) h :=
  box.mpr ⟨0,0,0,by omega,by omega,by omega,by omega,by omega,by omega,by ring⟩

theorem max_mem (d h : Nat) : (h:Int)*D d∈Sums (core d) h :=
  box.mpr ⟨h,h,h,by omega,by omega,by omega,by omega,by omega,by omega,by unfold D; ring⟩

theorem zero (d : Nat) : (0:Int)∈core d := sum_one.mp (zero_mem d 1)

theorem last (d : Nat) : D d∈core d := by
  simpa using sum_one.mp (max_mem d 1)

theorem bounds (a : x∈Sums (core d) h) : 0 ≤ x ∧ x ≤ (h:Int)*D d := by
  obtain ⟨i,j,k,ai,bi,aj,bj,ak,bk,rfl⟩ := box.mp a
  have p : 0 ≤ M d := by have := m_pos d; omega
  have q : 0 ≤ N d := by have := n_pos d; omega
  have i0 := mul_nonneg ai p
  have k0 := mul_nonneg ak q
  have i1 := mul_le_mul_of_nonneg_right bi p
  have k1 := mul_le_mul_of_nonneg_right bk q
  unfold D
  rw [mul_add,mul_add,mul_one]
  omega

theorem reflect (a : x∈Sums (core d) h) : (h:Int)*D d-x∈Sums (core d) h := by
  obtain ⟨i,j,k,ai,bi,aj,bj,ak,bk,rfl⟩ := box.mp a
  exact box.mpr ⟨h-i,h-j,h-k,by omega,by omega,by omega,by omega,by omega,by omega,
    by unfold D; ring⟩

/-- Cover an interval by translates of a shorter interval. -/
theorem cover {l r : Int} (u : r ≤ l+1)
    (a : 0 ≤ x) (b : x ≤ (h:Int)*r+l) :
    ∃ i : Int, 0 ≤ i ∧ i ≤ h ∧ 0 ≤ x-i*r ∧ x-i*r ≤ l := by
  induction h with
  | zero =>
    rw [Int.natCast_zero,zero_mul,zero_add] at b
    exact ⟨0,by omega,by omega,by simpa,by simpa⟩
  | succ h ih =>
    by_cases g : x ≤ (h:Int)*r+l
    · obtain ⟨i,p,q,s,t⟩ := ih g
      exact ⟨i,p,by omega,s,t⟩
    refine ⟨h+1,by omega,by omega,?_,?_⟩ <;>
      simp only [Int.natCast_succ,add_mul,one_mul] at b ⊢ <;> omega


theorem full (p : T d + 1 ≤ h) (a : 0 ≤ x) (b : x ≤ (h:Int)*D d) :
    x∈Sums (core d) h := by
  have l : M d ≤ (h:Int)+1 := by unfold T at p; unfold M; omega
  have u : N d ≤ (h:Int)*(M d+1)+1 := by
    have f := mul_le_mul_of_nonneg_right (show (d:Int)+1 ≤ (h:Int) by unfold T at p; omega)
      (show 0 ≤ M d by have := m_pos d; omega)
    unfold N
    rw [mul_add (h:Int),mul_one]
    unfold T at p
    omega
  obtain ⟨k,a₁,b₁,c,e⟩ := cover (h := h) u a (by unfold D at b; linarith)
  obtain ⟨i,a₂,b₂,f,g⟩ := cover (h := h) l c (by rw [mul_add,mul_one] at e; exact e)
  exact box.mpr ⟨i,x-k*N d-i*M d,k,a₂,b₂,f,g,a₁,b₁,by ring⟩

theorem cutoff (d : Nat) : Cutoff (core d) 0 (T d + 1) := by
  refine ⟨by unfold T; omega,by omega,?_⟩
  intro h p x a
  have b := (bounds (a _ (zero d))).1
  have c := (bounds (a _ (last d))).2
  rw [Int.natCast_succ,add_mul,one_mul] at c
  exact full p (by omega) (by omega)

theorem t_cast (d : Nat) : (T d:Int) = 2*(d:Int)+1 := by unfold T; omega

theorem short (d : Nat) : (T d:Int)*(M d+1) < Z d + N d := by
  rw [t_cast]
  unfold Z U N M
  have a : 0 ≤ (d:Int) := by omega
  linarith

theorem z_lt (d : Nat) : Z d < N d := by unfold Z U N; omega

theorem short₂ (d : Nat) : (T d:Int)*(M d+1) < 2*N d := by
  have := short d
  have := z_lt d
  omega

theorem z_eq (d : Nat) : Z d = (d:Int)*M d + (M d-1) := by
  unfold Z U
  ring

theorem z_shift (d : Nat) : Z d+N d = (2*(d:Int)+2)*M d+((d:Int)+2) := by
  unfold Z U N
  ring

theorem bottom {i : Int} (b : i ≤ (d:Int)) :
    i*M d+(M d-1)∉Sums (core d) (T d) := by
  intro a
  obtain ⟨r,s,k,p,q,u,v,w,_,e⟩ := box.mp a
  have m : 0 ≤ M d := by have := m_pos d; omega
  have n : 0 ≤ N d := by have := n_pos d; omega
  have r₀ := mul_nonneg p m
  by_cases f : 1 ≤ k
  · have l := mul_le_mul_of_nonneg_right f n
    have g := mul_le_mul_of_nonneg_right b m
    have t := z_lt d
    rw [one_mul] at l
    rw [z_eq] at t
    omega
  rw [show k=0 by omega,zero_mul] at e
  by_cases l : r ≤ i
  · have g := mul_le_mul_of_nonneg_right l m
    have t : (T d:Int)+1 < M d := by rw [t_cast]; unfold M; omega
    omega
  have g := mul_le_mul_of_nonneg_right (show i+1 ≤ r by omega) m
  rw [add_mul,one_mul] at g
  omega

/-- An entire residue class is missing, even at the last incomplete order. -/
theorem forbidden (d : Nat) (q : Int) : Z d+q*N d∉Sums (core d) (T d) := by
  intro a
  obtain ⟨r,s,k,p,b,u,v,w,f,e⟩ := box.mp a
  have m : 0 ≤ M d := by have := m_pos d; omega
  have n : 0 ≤ N d := by have := n_pos d; omega
  by_cases g : k < q
  · have t := short d
    rw [mul_add,mul_one] at t
    have l := mul_le_mul_of_nonneg_right (show k+1 ≤ q by omega) n
    rw [add_mul,one_mul] at l
    have j := mul_le_mul_of_nonneg_right b m
    omega
  by_cases j : q < k
  · have t := z_lt d
    have l := mul_le_mul_of_nonneg_right (show q+1 ≤ k by omega) n
    rw [add_mul,one_mul] at l
    have r₀ := mul_nonneg p m
    omega
  rw [show q=k by omega] at e
  apply bottom (d := d) (i := (d:Int)) le_rfl
  rw [←z_eq]
  exact box.mpr ⟨r,s,0,p,b,u,v,by omega,by omega,by rw [zero_mul]; omega⟩

#print axioms vertices_card
#print axioms full
#print axioms forbidden

end AbelianSpectra.Cube
