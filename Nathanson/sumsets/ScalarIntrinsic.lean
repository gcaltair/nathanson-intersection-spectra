import ScalarMap

/-!
# One ambient-independent horizon

The order from which the elementary implication x+C ⊆ (h+1)C → x ∈ hC
always holds suffices in both problems, regardless of the modulus.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Indexed Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
    {f : G →+ H} {C : Set G} {e N : Nat}

theorem full_of_recovery (z : 0∈C) (s : C.Finite) (b : (Span C).Finite) (t : Cutoff C 0 N) :
    Full C N := by
  have a := finite_full s z b
  refine ⟨z,by have := t.large; omega,?_⟩
  intro x p
  refine Recoverable.fill (C:=C) ?_ t le_rfl
  refine ⟨max 1 (b.toFinset.card-1),?_⟩
  intro y g
  exact a.high (Nat.le_add_left _ _) (span_add p ⟨_,g⟩)

theorem intrinsic [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (s : C.Finite) (z : 0∈C) (t : Cutoff C 0 N) (X : Set Nat) :
    (X∈SumH Q C ↔ InitialTail (fun h => h∈X) N ∧ IndexTest C e N (X∩upto N)) ∧
    (X∈SumHstar C ↔ InitialTail (fun h => h∈X) N ∧ ChainTest C e N (X∩upto N)) := by
  rcases Nat.eq_zero_or_pos e with rfl|p
  · rw [(neutral_zero C).indexed,(neutral_zero C).chain]
    exact pure_both Q m s z t X
  have a := full_of_recovery z s (span_finite m p s) t
  exact ⟨a.indexed Q m s X,a.chain m s X⟩

def Maximal (C : Set G) (N : Nat) : Set (Set Nat) :=
  {X | InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)}

theorem upper [Infinite H] (Q : Type w) [Infinite Q] (i : Function.Injective f)
    (s : C.Finite) (z : 0∈C) (t : Cutoff C 0 N) :
    SumH Q (f '' C) ⊆ Maximal C N ∧ SumHstar (f '' C) ⊆ Maximal C N := by
  obtain ⟨_,m⟩ := modulus_exists H
  have r (X : Set Nat) := intrinsic Q m (s.image f) ⟨0,z,map_zero f⟩ (map_cutoff i z t) X
  constructor
  · intro X p
    obtain ⟨a,b⟩ := (r X).1.mp p
    exact ⟨a,(free_map i).mp (to_free b)⟩
  intro X p
  obtain ⟨a,b⟩ := (r X).2.mp p
  exact ⟨a,(free_map i).mp (to_free (to_index b))⟩

theorem chain_embedding [Infinite G] [Infinite H] (i : Function.Injective f)
    (s : C.Finite) (z : 0∈C) (m : Modulus G e) (n : Modulus H e) (a : Reflects f C e) :
    SumHstar (f '' C) = SumHstar C := by
  obtain ⟨N,t⟩ := cutoff_exists s z 0
  ext X
  rw [(intrinsic Nat n (s.image f) ⟨0,z,map_zero f⟩ (map_cutoff i z t) X).2,
    (intrinsic Nat m s z t X).2,chain_map i z a]

theorem regular_embedding [Infinite G] [Infinite H] (Q : Type w) [Infinite Q]
    (i : Function.Injective f) (s : C.Finite) (z : 0∈C)
    (m : Modulus G 0) (n : Modulus H 0) :
    SumH Q (f '' C) = SumH Q C ∧ SumHstar (f '' C) = SumHstar C := by
  obtain ⟨N,t⟩ := cutoff_exists s z 0
  constructor <;> ext X
  · rw [(pure_both Q n (s.image f) ⟨0,z,map_zero f⟩ (map_cutoff i z t) X).1,
      (pure_both Q m s z t X).1,free_map i]
  rw [(pure_both Q n (s.image f) ⟨0,z,map_zero f⟩ (map_cutoff i z t) X).2,
    (pure_both Q m s z t X).2,free_map i]

theorem span_regular (s : C.Finite) (p : (Span C).Infinite) : Modulus G 0 := by
  obtain ⟨e,m⟩ := modulus_exists G
  rcases Nat.eq_zero_or_pos e with rfl|b
  · exact m
  exact (p (span_finite m b s)).elim

theorem infinite_span [Infinite G] [Infinite H] (Q : Type w) [Infinite Q]
    (i : Function.Injective f) (s : C.Finite) (z : 0∈C) (p : (Span C).Infinite) :
    SumH Q (f '' C) = SumH Q C ∧ SumHstar (f '' C) = SumHstar C := by
  apply regular_embedding Q i s z (span_regular s p)
  apply span_regular (s.image f)
  rw [span_map]
  exact p.image i.injOn

#print axioms intrinsic
#print axioms upper
#print axioms chain_embedding
#print axioms infinite_span
end AbelianSpectra.Scalar
