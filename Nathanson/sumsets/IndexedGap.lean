import ScalarIntrinsic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card

/-!
# The additive upper bound can be strict even for unrestricted indexing

On a six-element core in (ℤ/20) × (ℤ/2) × B, with B of exponent at most
two, simultaneous success at 3 and 4 forces success at 2. Pure addition
of common sums would allow failure at 2 alone.
-/
set_option autoImplicit false
namespace AbelianSpectra.IndexedGap
open Scalar Nathanson
universe u v

abbrev K := ZMod 20 × ZMod 2

def pt : Fin 6 → K
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (19,0)
  | 3 => (7,1)
  | 4 => (9,1)
  | _ => (18,1)

def base : Set K := Set.range pt
def w : K := (3,0)
def y : K := (11,0)

/-- The masks use index a + 20b for a point (a,b).
The first is exact for two summands. For three we only need an upper bound. -/
def bit (m : Nat) (x : K) := m.testBit (x.1.val+20*x.2.val)
def two (x : K) : Bool := bit 964153917607 x
def three (x : K) : Bool := bit 1056540975615 x

set_option maxHeartbeats 1000000 in
theorem tab_two : ∀ x : K, two x ↔ ∃ i j, x=pt i+pt j := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem tab_three : ∀ (x : K) (i : Fin 6), two x → three (pt i+x) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem tab_shadow : ∀ x : K, (∀ i, three (x+pt i)) → two x ∨ x=w := by decide +kernel

theorem tab_missing : ∀ x : K, two x → ¬two (y-x) := by decide +kernel

theorem tab_absorb : ∀ i, ∃ j, two (w+pt i-pt j) := by decide +kernel

theorem tab_double : ∀ x : K, two (y-(x+x)) ∨ y-(x+x)=w ∨
    two (y-((w+w)-(x+x))) ∨ y-((w+w)-(x+x))=w := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem tab_four : ∀ x : K, x≠y → ∃ a : K, two a ∧ two (x-a) := by decide +kernel

theorem letters : Function.Injective pt := by
  intro i j
  exact (show ∀ i j, pt i=pt j → i=j by decide +kernel) i j

theorem zero_base : 0∈base := ⟨0,rfl⟩
theorem one_pt (i : Fin 6) : pt i∈Sums base 1 := sum_one.mpr ⟨i,rfl⟩

theorem pair {x : K} : x∈Sums base 2 ↔ two x := by
  rw [tab_two]
  constructor
  · intro t
    obtain ⟨_,⟨i,rfl⟩,a,p,rfl⟩ := sum_succ.mp t
    obtain ⟨j,rfl⟩ := sum_one.mp p
    exact ⟨i,j,rfl⟩
  rintro ⟨i,j,rfl⟩
  exact sum_add (one_pt i) (one_pt j)

theorem triple {x : K} (p : x∈Sums base 3) : three x := by
  obtain ⟨_,⟨i,rfl⟩,a,t,rfl⟩ := sum_succ.mp p
  exact tab_three _ i (pair.mp t)

theorem missing : y∉Sums base 4 := by
  intro u
  obtain ⟨a,p,b,t,rfl'⟩ := sum_succ.mp u
  obtain ⟨c,q,d,v,rfl⟩ := sum_succ.mp t
  have o : a+c∈Sums base 2 := sum_add (sum_one.mpr p) (sum_one.mpr q)
  apply tab_missing (a+c) (pair.mp o)
  rw [←rfl',←add_assoc,add_sub_cancel_left]
  exact pair.mp v

theorem four {x : K} (u : x≠y) : x∈Sums base 4 := by
  obtain ⟨a,p,q⟩ := tab_four x u
  have e := sum_add (pair.mpr q) (pair.mpr p)
  rwa [sub_add_cancel] at e

theorem full_univ (z : K) : z∈Sums base 5 := by
  by_cases r : z=y
  · subst z
    have p := sum_add (four (x:=y-pt 1) (by decide +kernel)) (one_pt 1)
    rwa [sub_add_cancel] at p
  exact pad_zero zero_base (four r) (by decide)

theorem five : Full base 5 := ⟨zero_base,by decide,fun z _ => full_univ z⟩

theorem iso : Isolated {0} 2 2 base w := by
  refine ⟨Set.finite_range _,zero_base,fun _ _ _ p _ => p,?_,?_,four (by decide +kernel)⟩
  · rintro _ rfl
    rw [sub_zero,pair]
    decide +kernel
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,t⟩ := tab_absorb i
  have s := sum_add (pair.mpr t) (one_pt j)
  rwa [sub_add_cancel] at s

theorem shadow {z : K} (g : ∀ c∈base, z+c∈Sums base 3) :
    z∈Sums base 2 ∨ z=w := by
  rw [pair]
  exact tab_shadow z fun i => triple (g _ ⟨i,rfl⟩)

def omitTwo : Set Nat := {h | 0<h ∧ h≠2}

def chosen (i : Nat) : K := if i=2 then w else 0

theorem picks : chosen∈Picks base (omitTwo∩upto 5) 5 := by
  refine ⟨fun t => Nat.lt_irrefl _ t.1.1,⟨⟨by decide,by decide⟩,show 1≤5 by decide⟩,
    fun _ => full_univ _,?_,?_⟩
  · intro i h
    exact ite_eq_right (by omega)
  intro i b l n
  obtain ⟨h,t,r⟩ := b
  have q : i≤5 := r.trans t.2
  have e : i=2 := Classical.byContradiction fun s => n ⟨⟨by omega,s⟩,q⟩
  subst i
  have g := iso.gap 0 rfl
  rw [sub_zero] at g
  exact g

theorem pure_row {i : Nat} {x : K}
    (p : Gen (Seed base (omitTwo∩upto 5) chosen) 0 ∅ i x) :
    x∈Extra base 2 w i := by
  induction p with
  | zero => exact .inl (sums_zero _)
  | scalar t => exact False.elim t
  | add _ _ a b => exact (iso.table le_rfl).plus _ _ _ _ a b
  | @given i x t =>
    rcases t with ⟨b,⟨rfl,v⟩|⟨l,g,rfl⟩⟩
    · exact .inl (sum_one.mpr v)
    obtain ⟨h,t,r⟩ := b
    have q : i≤5 := r.trans t.2
    have e : i=2 := Classical.byContradiction fun s => g ⟨⟨by omega,s⟩,q⟩
    exact .inr ⟨e,ite_eq_left e⟩

theorem allowed : omitTwo∈Scalar.Maximal base 5 := by
  refine ⟨fun i j l _ _ => ⟨by omega,by omega⟩,chosen,picks,?_⟩
  intro i v x p
  exact (pure_row p).resolve_right (fun t => v.1.2 t.1)

section
variable {G : Type u} [AddCommGroup G] {f : K →+ G} {A : Set G}

theorem six_points (i : Function.Injective f) : (f '' base).ncard=6 := by
  rw [Set.ncard_image_of_injective _ i,base,Set.ncard_range_of_injective letters,Nat.card_fin]

theorem ambient_allowed (i : Function.Injective f) : omitTwo∈Scalar.Maximal (f '' base) 5 :=
  ⟨allowed.1,(free_map i).mpr allowed.2⟩

/-- Each ambient double is the image of a double in K. -/
def Doubles (f : K →+ G) := ∀ a : G, ∃ x, a+a=f (x+x)

theorem force_y (i : Function.Injective f) (s : Doubles f) (c : f '' base⊆A)
    (v : f w∈Sums A 2) : f y∈Sums A 4 := by
  obtain ⟨a,r,b,t,e⟩ := sum_succ.mp v
  have u : a+a∈Sums A 2 := sum_add (sum_one.mpr r) (sum_one.mpr r)
  have j : b+b∈Sums A 2 := sum_add t t
  obtain ⟨x,h⟩ := s a
  have k : b+b=f ((w+w)-(x+x)) := by
    rw [map_sub,map_add,←e,←h]
    abel
  have step (z : K) (p : f z∈Sums A 2) (q : two (y-z) ∨ y-z=w) :
      f y∈Sums A 4 := by
    have m : f (y-z)∈Sums A 2 := by
      rcases q with l|l
      · exact sum_mono ((membership i).mpr (pair.mpr l)) c
      rwa [l]
    have g := sum_add m p
    rwa [map_sub,sub_add_cancel] at g
  rw [h] at u
  rw [k] at j
  rcases tab_double x with r|r|r
  · exact step _ u (.inl r)
  · exact step _ u (.inr r)
  exact step _ j r

theorem implication (i : Function.Injective f) (s : Doubles f)
    {Q : Type v} {L : Q → Set G} (c : (⋂ q, L q) = f '' base)
    (t : 3∈SumSpectrum L) (u : 4∈SumSpectrum L) : 2∈SumSpectrum L := by
  rw [spectrum_iff c] at t u ⊢
  have sub (q : Q) : f '' base⊆L q := fun _ v => Set.mem_iInter.mp (c.symm ▸ v) q
  refine ⟨by decide,?_⟩
  intro x p
  have g (z : K) (b : z∈base) : x+f z ∈ Sums (f '' base) 3 :=
    t.2 (fun q => sum_add (p q) (sum_one.mpr (sub q ⟨z,b,rfl⟩)))
  have l := g 0 zero_base
  rw [map_zero,add_zero,sums_map] at l
  obtain ⟨z,_,rfl⟩ := l
  have a : ∀ k∈base, z+k∈Sums base 3 := by
    intro k b
    apply (membership i).mp
    rw [map_add]
    exact g k b
  rcases shadow a with h|rfl
  · exact (membership i).mpr h
  exact False.elim (missing ((membership i).mp (u.2 fun q => force_y i s (sub q) (p q))))

theorem blocked (Q : Type v) (i : Function.Injective f) (s : Doubles f) :
    omitTwo∉SumH Q (f '' base) := by
  rintro ⟨L,_,c,e⟩
  have p : 3∈SumSpectrum L := e.symm ▸ show 3∈omitTwo from ⟨by decide,by decide⟩
  have q : 4∈SumSpectrum L := e.symm ▸ show 4∈omitTwo from ⟨by decide,by decide⟩
  have a := implication i s c p q
  rw [e] at a
  exact a.2 rfl
end

abbrev Ambient := K × (Nat → ZMod 2)
def embed : K →+ Ambient := (AddMonoidHom.id K).prod 0
def core : Set Ambient := embed '' base

theorem embed_inj : Function.Injective embed :=
  fun _ _ p => congrArg Prod.fst p

theorem embed_doubles : Doubles embed := by
  intro a
  refine ⟨a.1,Prod.ext rfl ?_⟩
  funext j
  exact (show ∀ r : ZMod 2, r+r=0 by decide +kernel) (a.2 j)

theorem core_finite : core.Finite := iso.finite.image embed

theorem core_full : Full core 5 := five.map embed

theorem core_cutoff : Cutoff core 0 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro h l z p
  have t := p 0 core_full.zero
  rw [add_zero] at t
  exact core_full.high l ⟨h+1,t⟩

theorem strict (Q : Type v) [Infinite Q] : SumH Q core ⊂ Scalar.Maximal core 5 := by
  refine ⟨?_,fun a => blocked Q embed_inj embed_doubles (a (ambient_allowed embed_inj))⟩
  obtain ⟨_,m⟩ := modulus_exists Ambient
  intro X s
  obtain ⟨t,p⟩ := (core_full.indexed Q m core_finite X).mp s
  exact ⟨t,to_free p⟩

#print axioms six_points
#print axioms letters
#print axioms iso
#print axioms implication
#print axioms ambient_allowed
#print axioms blocked
#print axioms core_cutoff
#print axioms strict
end AbelianSpectra.IndexedGap
