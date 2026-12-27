import IntegerMasks
import FiniteDefects

/-!
# An executable positive certificate for infinitely many equations

Each list entry (h,x) is a single exception. Kernel reduction checks
that every exception is a gap, that adding a core letter preserves
the specified rows, and that every pair of exceptions is accounted for.
The conclusion supplies the entire infinite table, including all heights
beyond the entries of the list.
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks
open Defects Nathanson Scalar
universe v
variable {Q : Type v} {A : List Nat} {L : List (Nat × Nat)} {h x n : Nat}
    {F : Set Nat}

def extra (L : List (Nat × Nat)) := {p : Nat × Int | ∃ y, (p.1,y)∈L ∧ (y:Int)=p.2}

def read (A : List Nat) (L : List (Nat × Nat)) (h x : Nat) : Bool :=
  (sums A h).testBit x || decide ((h,x)∈L)

def verify (A : List Nat) (L : List (Nat × Nat)) : Bool :=
  L.all fun p => (decide (1<p.1) && !(sums A p.1).testBit p.2) &&
    (A.all fun c => read A L (p.1+1) (p.2+c)) &&
    (L.all fun q => read A L (p.1+q.1) (p.2+q.2))

theorem read_iff : read A L h x ↔ (x:Int)∈layer (Core A) (extra L) h := by
  rw [read,Bool.or_eq_true,decide_eq_true_eq,sums_bit]
  refine or_congr_right ⟨fun g => ⟨x,g,rfl⟩,?_⟩
  rintro ⟨k,g,t⟩
  exact Int.natCast_inj.mp t ▸ g

theorem small (A : List Nat) : (Core A).Finite :=
  (List.finite_toSet A).image (fun c : Nat => (c:Int))

theorem bounded (L : List (Nat × Nat)) : (extra L).Finite := by
  apply ((List.finite_toSet L).image fun p => (p.1,(p.2:Int))).subset
  rintro ⟨i,z⟩ ⟨y,g,t⟩
  exact ⟨(i,y),g,Prod.ext rfl t⟩

theorem accepted (a : verify A L) : Closed (Core A) (extra L) := by
  have inspect {i z} (g : (i,z)∈L) : 1< i ∧ (z:Int)∉Sums (Core A) i ∧
      (∀ c∈A, read A L (i+1) (z+c)) ∧ (∀ p∈L, read A L (i+p.1) (z+p.2)) := by
    have b := List.all_eq_true.mp a (i,z) g
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at b
    exact ⟨b.1.1.1,fun t => Bool.noConfusion (b.1.1.2.symm.trans (sums_bit.mpr t)),b.1.2,b.2⟩
  refine ⟨bounded L,?_,?_,?_,?_⟩
  · rintro i _ ⟨y,g,_⟩
    exact (inspect g).1
  · rintro i x ⟨y,g,u⟩
    change (y:Int)=x at u
    subst x
    exact (inspect g).2.1
  · rintro i x ⟨y,g,u⟩ _ ⟨c,r,rfl⟩
    change (y:Int)=x at u
    subst x
    rw [←Int.natCast_add]
    exact read_iff.mp ((inspect g).2.2.1 c r)
  rintro i x ⟨y,g,u⟩ j z ⟨v,k,w⟩
  change (y:Int)=x at u
  change (v:Int)=z at w
  subst x z
  rw [←Int.natCast_add]
  exact read_iff.mp ((inspect g).2.2.2 (j,v) k)

theorem projection (L : List (Nat × Nat)) :
    Prod.fst '' extra L={i | i ∈ L.map Prod.fst} := by
  ext i
  constructor
  · rintro ⟨⟨j,x⟩,⟨y,g,_⟩,rfl⟩
    exact List.mem_map.mpr ⟨(j,y),g,rfl⟩
  intro p
  obtain ⟨⟨j,y⟩,g,rfl⟩ := List.mem_map.mp p
  exact ⟨(j,y),⟨y,g,rfl⟩,rfl⟩

def Both (Q : Type v) (C : Set Int) (X : Set Nat) := X∈SumH Q C ∧ X∈SumHstar C

theorem certify (Q : Type v) [Infinite Q] (z : 0∈A) (a : verify A L)
    (f : ∀ i, i∈L.map Prod.fst ↔ i∈F) : Both Q (Core A) (excluded F) := by
  have r := accepted a
  have n : (Core A).Nonempty := ⟨0,0,z,rfl⟩
  have m := Strip.modulus_zero (AddMonoidHom.id Int) 1 (show (0:Int)<1 by decide)
  obtain ⟨S,u,_,v,w⟩ := r.realize m (small A) n (compatible_zero _ _)
  rw [projection,show {i | i ∈ L.map Prod.fst}=F from Set.ext f] at w
  have t : excluded F∈SumHstar (Core A) := ⟨S,as_chain u,v,w⟩
  exact ⟨sums_two.mpr (Compression.indexed_of_chain (small A)
    (infinite_iff.mpr inferInstance) (sums_six.mp t)),t⟩

theorem Both.shorten [Infinite Q] {X : Set Nat} (s : Both Q (Core A) X) (z : 0∈A)
    (l : 1≤n) : Both Q (Core A) (X ∩ upto n) :=
  ⟨truncate_two (small A) ⟨0,z,rfl⟩ l s.1,truncate_six (small A) ⟨0,z,rfl⟩ l s.2⟩

#print axioms accepted
#print axioms certify
#print axioms Both.shorten
end AbelianSpectra.Masks
