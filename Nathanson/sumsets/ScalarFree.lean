import ScalarDP

/-!
# The purely additive upper bound

Forget all scalar constraints, and allow just sums of the chosen requests.
For a large class of groups this upper bound is already attained by a
strictly descending sequence.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Indexed Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {C D : Set G}
    {Y : Set Nat} {e h N : Nat} {w : Nat → G}
    {U : Nat → Set G} {x : G}

def FreeTest (C : Set G) (N : Nat) (Y : Set Nat) : Prop :=
  ∃ w∈Picks C Y N, Clean C Y (Rows 0 (Seed C Y w) ∅)

def Neutral (C : Set G) (e : Nat) := Span C ∩ multiples G e ⊆ Sums C e

theorem neutral_zero (C : Set G) : Neutral C 0 :=
  fun _ t => sum_zero.mpr (scalar_zero t.2)

theorem Full.neutral (a : Full C N) (b : N≤e) : Neutral C e :=
  fun _ t => a.high b t.1

theorem neutral_small (z : 0∈C) (s : ∀ x∈Span C, x∈multiples G e → x=0) :
    Neutral C e := by
  intro x p
  rw [s x p.1 p.2]
  exact pad_zero z (sums_zero _) (Nat.zero_le _)

theorem Gen.sums (s : C⊆U 1) (r : x∈Sums C h) : Gen U e D h x := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp r]; exact .zero
  | succ k ih =>
    obtain ⟨a,t,b,g,rfl⟩ := sum_succ.mp r
    rw [Nat.add_comm]
    exact .add (.given (s t)) (ih g)

theorem Gen.swap {j : Nat} {B : Set G} (r : Gen U e D h x)
    (s : D⊆Rows j U B e) : Gen U j B h x := by
  induction r with
  | zero => exact .zero
  | given t => exact .given t
  | scalar t => exact s t
  | add _ _ a b => exact .add a b

theorem pure_lower (e : Nat) (U : Nat → Set G) (h : Nat) :
    Rows 0 U ∅ h ⊆ Forced e U h :=
  fun _ r _ _ => Gen.swap r (Set.empty_subset _)

theorem to_index (a : ChainTest C e N Y) : IndexTest C e N Y := by
  obtain ⟨w,p,D,_,g,c⟩ := a
  exact ⟨w,p,fun h t _ r => c h t (r D g)⟩

theorem to_free (a : IndexTest C e N Y) : FreeTest C N Y := by
  obtain ⟨w,p,c⟩ := a
  exact ⟨w,p,fun h t _ r => c h t (pure_lower e _ h r)⟩

omit [AddCommGroup G] in
theorem seed_first (p : 1∈Y) : C ⊆ Seed C Y w 1 :=
  fun _ t => ⟨⟨_,p,le_rfl⟩,.inl ⟨rfl,t⟩⟩

theorem Neutral.forced (a : Neutral C e) (p : w∈Picks C Y N) (h : Nat) :
    Forced e (Seed C Y w) h = Rows 0 (Seed C Y w) ∅ h := by
  refine Set.Subset.antisymm ?_ (pure_lower e _ h)
  intro x u
  exact Gen.swap (u _ (span_fits e p)) (fun _ r => Gen.sums (seed_first p.2.1) (a r))

theorem Neutral.chain (a : Neutral C e) : ChainTest C e N Y ↔ FreeTest C N Y := by
  refine ⟨fun r => to_free (to_index r),?_⟩
  rintro ⟨w,p,c⟩
  have o : 0∈Span C ∩ multiples G e := ⟨⟨0,sums_zero _⟩,0,nsmul_zero e⟩
  refine ⟨w,p,_,⟨0,o⟩,span_fits e p,fun h t _ r => c h t ?_⟩
  exact Gen.swap r (fun _ g => Gen.sums (seed_first p.2.1) (a g))

theorem Neutral.indexed (a : Neutral C e) : IndexTest C e N Y ↔ FreeTest C N Y :=
  ⟨to_free,fun s => to_index (a.chain.mpr s)⟩

theorem pure_both [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G 0) (f : C.Finite) (z : 0∈C) (u : Cutoff C 0 N) (X : Set Nat) :
    (X∈SumH Q C ↔ InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)) ∧
    (X∈SumHstar C ↔ InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)) := by
  have t : Cutoff (Shift C (-0)) 0 N := by rwa [unchanged]
  rw [prefix_two Q f z m t (by omega),prefix_six f z m t,unchanged,
    (neutral_zero C).indexed,(neutral_zero C).chain]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem finite_both [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G e) (f : C.Finite) (a : Full C N) (s : Neutral C e) (X : Set Nat) :
    (X∈SumH Q C ↔ InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)) ∧
    (X∈SumHstar C ↔ InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)) := by
  rw [a.indexed Q m f,a.chain m f,s.indexed,s.chain]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms Neutral.forced
#print axioms Neutral.chain
#print axioms Neutral.indexed
#print axioms pure_both
#print axioms finite_both
end AbelianSpectra.Scalar
