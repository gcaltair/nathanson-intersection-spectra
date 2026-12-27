import ScalarRunTests
import ScalarFactor

/-!
# Executable decision procedures for the two scalar criteria

In the standard normalization C contains zero, Y consists of the successes
through n, and E enumerates eG. The Boolean functions require only group
operations and decidable equality. The proofs of index_iff, chain_iff and
free_iff apply to finite groups as well as infinite ones.

In an infinite group with modulus e, fixed_index and fixed_chain decide
whether a finite Y is the exact spectrum. For arbitrary spectra, fixed_prefix
separates the finite computation from the necessary and sufficient condition
on the tail. The index type Q is fixed throughout and may be uncountable.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run
open Indexed Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {H : Type v} [AddCommGroup H] {f : G →+ H}
  {C E : Finset G} {Y : Finset Nat} {e n h : Nat} {a : G}

def free (C : Finset G) (n : Nat) (Y : Finset Nat) : Bool :=
  search C n Y (checkFree C n Y)

/-- If the scalar degree is zero or lies beyond every tested success,
the scalar generators impose no further restriction. -/
abbrev Bypass (e : Nat) (Y : Finset Nat) := e=0 ∨ ∀ h∈Y, h<e

def index (C E : Finset G) (e n : Nat) (Y : Finset Nat) : Bool :=
  if Bypass e Y then free C n Y else search C n Y (checkIndex C E e n Y)

def chain (C E : Finset G) (e n : Nat) (Y : Finset Nat) : Bool :=
  if Bypass e Y then free C n Y else search C n Y (checkChain C E e n Y)

omit [DecidableEq G] in
theorem bypass_chain (b : Bypass e Y) :
    ChainTest (C:Set G) e n Y ↔ FreeTest (C:Set G) n Y := by
  rcases b with rfl|b
  · exact (neutral_zero _).chain
  refine ⟨fun g => to_free (to_index g),?_⟩
  rintro ⟨w,p,c⟩
  have z : (0:G)∈Span (C:Set G) ∩ multiples G e := ⟨⟨_,sums_zero _⟩,0,nsmul_zero _⟩
  refine ⟨_,p,_,⟨_,z⟩,span_fits e p,?_⟩
  intro h t x r
  exact c h t (Gen.swap (Gen.early r (b _ t) ∅) (Set.empty_subset _))

omit [DecidableEq G] in
theorem bypass_index (b : Bypass e Y) :
    IndexTest (C:Set G) e n Y ↔ FreeTest (C:Set G) n Y :=
  ⟨to_free,fun g => to_index ((bypass_chain b).mpr g)⟩

theorem free_iff (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    free C n Y = true ↔ FreeTest (C:Set G) n Y :=
  search_spec s l (P:=fun U => Clean (C:Set G) Y (Rows 0 U ∅))
    (fun _ o => checkFree_spec o l) (fun _ _ c => c)

theorem index_iff (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    index C E e n Y = true ↔ IndexTest (C:Set G) e n Y := by
  rw [index]
  split
  next b => rw [bypass_index b,free_iff s l]
  exact search_spec s l (P:=fun U => Clean (C:Set G) Y (Forced e U))
    (fun _ o => checkIndex_spec q o l)
    (fun _ _ c h t _ r => c h t (pure_lower e _ h r))

theorem chain_iff (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    chain C E e n Y = true ↔ ChainTest (C:Set G) e n Y := by
  rw [chain]
  split
  next b => rw [bypass_chain b,free_iff s l]
  refine search_spec s l
    (P:=fun U => ∃ D : Set G, D.Nonempty ∧ Fits e U D ∧ Clean (C:Set G) Y (Rows e U D))
    (fun _ o => checkChain_spec q s o l) ?_
  rintro w _ ⟨D,_,_,c⟩
  exact fun h t _ r => c h t (Gen.swap r (Set.empty_subset _))

theorem free_false_iff (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    free C n Y = false ↔ ¬FreeTest (C:Set G) n Y :=
  Bool.eq_false_iff.trans (not_congr (free_iff s l))

theorem index_false_iff (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    index C E e n Y = false ↔ ¬IndexTest (C:Set G) e n Y :=
  Bool.eq_false_iff.trans (not_congr (index_iff q s l))

theorem chain_false_iff (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    chain C E e n Y = false ↔ ¬ChainTest (C:Set G) e n Y :=
  Bool.eq_false_iff.trans (not_congr (chain_iff q s l))

theorem fixed_index [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    index C E e n Y = true ↔ (Y:Set Nat)∈SumH Q (C:Set G) :=
  (index_iff q s l).trans (finite_two Q m C.finite_toSet s l).symm

theorem fixed_chain [Infinite G] (m : Modulus G e)
    (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    chain C E e n Y = true ↔ (Y:Set Nat)∈SumHstar (C:Set G) :=
  (chain_iff q s l).trans (finite_six m C.finite_toSet s l).symm

theorem fixed_free [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (b : Neutral (C:Set G) e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    (free C n Y = true ↔ (Y:Set Nat)∈SumH Q (C:Set G)) ∧
    (free C n Y = true ↔ (Y:Set Nat)∈SumHstar (C:Set G)) := by
  rw [free_iff s l,finite_two Q m C.finite_toSet s l,finite_six m C.finite_toSet s l,
    b.indexed,b.chain]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem fixed_prefix [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (q : (E:Set G)=multiples G e) (s : 0∈C) (t : Cutoff (C:Set G) 0 n)
    {X : Set Nat} (p : (Y:Set Nat)=X∩upto n) :
    (X∈SumH Q (C:Set G) ↔ InitialTail (fun h => h∈X) n ∧ index C E e n Y=true) ∧
    (X∈SumHstar (C:Set G) ↔ InitialTail (fun h => h∈X) n ∧ chain C E e n Y=true) := by
  have l : (Y:Set Nat)⊆upto n := by rw [p]; exact Set.inter_subset_right
  rw [index_iff q s l,chain_iff q s l,p]
  exact intrinsic Q m C.finite_toSet s t X

/-- No enumeration of H is needed if G is a model containing all of eH. -/
theorem fixed_model [Infinite H] (Q : Type w) [Infinite Q] (m : Modulus H e)
    (i : Function.Injective f) (r : f '' multiples G e=multiples H e)
    (q : (E:Set G)=multiples G e) (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    (index C E e n Y = true ↔ (Y:Set Nat)∈SumH Q (f '' (C:Set G))) ∧
    (chain C E e n Y = true ↔ (Y:Set Nat)∈SumHstar (f '' (C:Set G))) := by
  have z : 0∈f '' (C:Set G) := ⟨0,s,map_zero f⟩
  have a : Reflects f C e := by
    intro x _ b
    rw [←r] at b
    obtain ⟨y,t,u⟩ := b
    exact i u ▸ t
  rw [index_iff q s l,chain_iff q s l,
    finite_two Q m (C.finite_toSet.image f) z l,finite_six m (C.finite_toSet.image f) z l,
    index_map i r C.finite_toSet,chain_map i s a]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Choose any origin belonging to the prescribed finite core. -/
def centered (C : Finset G) (a : G) := C.image (fun x => x-a)

theorem view_centered : (centered C a : Set G) = Shift C (-a) := by
  ext x
  change x∈C.image (fun y => y-a) ↔ x- -a∈C
  rw [Finset.mem_image,sub_neg_eq_add]
  exact ⟨fun ⟨y,t,r⟩ => by rw [←r,sub_add_cancel]; exact t,
    fun t => ⟨_,t,add_sub_cancel_right _ _⟩⟩

theorem fixed_arbitrary [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (q : (E:Set G)=multiples G e) (v : a∈C) (l : (Y:Set Nat)⊆upto n) :
    (index (centered C a) E e n Y = true ↔ (Y:Set Nat)∈SumH Q (C:Set G)) ∧
    (chain (centered C a) E e n Y = true ↔ (Y:Set Nat)∈SumHstar (C:Set G)) := by
  have z : 0∈centered C a := Finset.mem_image.mpr ⟨_,v,sub_self _⟩
  rw [fixed_index Q m q z l,fixed_chain m q z l,view_centered,
    (translate Q C.finite_toSet v).1,(translate Q C.finite_toSet v).2]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A finite list of every accepted prefix, represented as a finite set.
Only the orders are enumerated here, never the elements of the ambient group. -/
def catalogue (n : Nat) (test : Finset Nat → Bool) : Finset (Finset Nat) :=
  (Finset.range (n+1)).powerset.filter (fun Y => test Y = true)

theorem mem_catalogue {test : Finset Nat → Bool} :
    Y∈catalogue n test ↔ (Y:Set Nat)⊆upto n ∧ test Y=true := by
  rw [catalogue,Finset.mem_filter,Finset.mem_powerset,Finset.subset_range]
  exact and_congr ⟨fun g _ t => Nat.le_of_lt_succ (g _ t),fun g _ t => Nat.lt_succ_of_le (g t)⟩ Iff.rfl

/-- The spectra described by a finite prefix catalogue with the tail rule. -/
def profiles (n : Nat) (L : Finset (Finset Nat)) : Set (Set Nat) :=
  {X | InitialTail (fun h => h∈X) n ∧ ∃ Y∈L, (Y:Set Nat)=X∩upto n}

theorem profiles_iff {X : Set Nat} (p : (Y:Set Nat)=X∩upto n) (test : Finset Nat → Bool) :
    X∈profiles n (catalogue n test) ↔ InitialTail (fun h => h∈X) n ∧ test Y=true := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Z,a,b⟩
    rw [Finset.coe_injective (p.trans b.symm)]
    exact (mem_catalogue.mp a).2
  intro t
  have l : (Y:Set Nat)⊆upto n := by rw [p]; exact Set.inter_subset_right
  exact ⟨Y,mem_catalogue.mpr ⟨l,t⟩,p⟩

/-- With a certified recovery bound, a pair of executable finite catalogues
describes both full families, including their infinite members. -/
theorem fixed_all [Infinite G] (Q : Type w) [Infinite Q] (m : Modulus G e)
    (q : (E:Set G)=multiples G e) (s : 0∈C) (t : Cutoff (C:Set G) 0 n) :
    SumH Q (C:Set G) = profiles n (catalogue n (index C E e n)) ∧
    SumHstar (C:Set G) = profiles n (catalogue n (chain C E e n)) := by
  have b (X : Set Nat) : ∃ Y : Finset Nat, (Y:Set Nat)=X∩upto n := by
    have v : (X∩upto n).Finite := (upto_fin n).subset Set.inter_subset_right
    exact ⟨v.toFinset,v.coe_toFinset⟩
  constructor <;> ext X <;> obtain ⟨Y,p⟩ := b X
  · rw [profiles_iff p]
    exact (fixed_prefix Q m q s t p).1
  rw [profiles_iff p]
  exact (fixed_prefix Q m q s t p).2

/-- In particular, integer input needs no scalar image supplied by the user. -/
theorem fixed_torsionFree [Infinite G] [HasUniqueDiv G] (Q : Type w) [Infinite Q]
    (s : 0∈C) (l : (Y:Set Nat)⊆upto n) :
    (free C n Y = true ↔ (Y:Set Nat)∈SumH Q (C:Set G)) ∧
    (free C n Y = true ↔ (Y:Set Nat)∈SumHstar (C:Set G)) := by
  have m : Modulus G 0 := by
    refine ⟨(Set.finite_singleton 0).subset (fun _ u => scalar_zero u),?_⟩
    intro k b
    apply Nat.zero_dvd.mpr
    exact Classical.byContradiction fun g =>
      Set.infinite_range_of_injective (nsmul_right_injective (M:=G) g) b
  exact fixed_free Q m (neutral_zero _) s l

#print axioms fixed_all
#print axioms fixed_torsionFree
#print axioms free_iff
#print axioms index_iff
#print axioms chain_iff
#print axioms fixed_index
#print axioms fixed_chain
#print axioms fixed_free
#print axioms fixed_prefix
#print axioms fixed_model
#print axioms fixed_arbitrary
end AbelianSpectra.Scalar.Run
