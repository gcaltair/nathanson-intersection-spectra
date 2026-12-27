import IntegerCertificates

/-!
# Negative certificates from translates of a later successful row
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks
open Defects Nathanson Scalar
universe v
variable {Q : Type v} {A : List Nat} {h n k x y : Nat}
    {T : Q → Set Int} {X : Set Nat} {z : Int}

def earlier (A : List Nat) (t : Nat) : Nat → Nat
| 0 => t
| i+1 => back A (earlier A t i)

def options (A : List Nat) (h k : Nat) := earlier A (sums A (h+k)) k

theorem permitted (p : 0∈A) (r : (⋂ q,T q)=Core A) (s : SumSpectrum T=X)
    (v : z∈Common T h) (t : h+k∈X) : Has (options A h k) z := by
  have ac {c} (a : c∈A) (q : Q) : (c:Int)∈T q :=
    Set.mem_iInter.mp (r.symm ▸ (show (c:Int)∈Core A from ⟨c,a,rfl⟩)) q
  induction k generalizing h z with
  | zero =>
    rw [←s,spectrum_iff r] at t
    exact has_sums.mpr (t.2 v)
  | succ k ih =>
    have w (c : Nat) (a : c∈A) : Has (options A (h+1) k) (z+c) := by
      apply ih (fun q => sum_add (v q) (sum_one.mpr (ac a q)))
      rwa [show h+1+k=h+k.succ by omega]
    have u := w 0 p
    rw [Int.natCast_zero,add_zero] at u
    unfold options at *
    rw [earlier,show h+(k+1)=h+1+k by omega]
    exact has_back.mpr ⟨u,w⟩

theorem restrict (p : 0∈A) (r : (⋂ q,T q)=Core A) (s : SumSpectrum T=X)
    (l : 1<h) (d : h∉X) (t : h+k∈X)
    (f : Includes (options A h k) (sums A h ||| n)) :
    ∃ z∈Common T h, Has n z := by
  obtain ⟨w,e,u,_⟩ := required r s
  have v := u h (show w h∈Requests (Core A) X w h from .inr ⟨l,d,rfl⟩)
  have b := has_or.mp (f.out (permitted p r s v t))
  exact ⟨_,v,b.resolve_left fun a => e.outside _ l d (has_sums.mp a)⟩

theorem force (p : 0∈A) (r : (⋂ q,T q)=Core A) (s : SumSpectrum T=X)
    (l : 1<h) (d : h∉X) (t : h+k∈X)
    (f : Includes (options A h k) (sums A h ||| 2^x)) : (x:Int)∈Common T h := by
  obtain ⟨z,g,a,b⟩ := restrict p r s l d t f
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at b
  rwa [show (x:Int)=z by omega]

theorem impossible {i j : Nat} (r : (⋂ q,T q)=Core A) (s : SumSpectrum T=X)
    (p : (x:Int)∈Common T i) (q : (y:Int)∈Common T j)
    (v : i+j∈X) (a : (sums A (i+j)).testBit (x+y)=false) : False := by
  rw [←s,spectrum_iff r] at v
  have u := v.2 (fun k => sum_add (p k) (q k))
  rw [←Int.natCast_add,←sums_bit,a] at u
  contradiction

#print axioms force
#print axioms impossible
end AbelianSpectra.Masks
