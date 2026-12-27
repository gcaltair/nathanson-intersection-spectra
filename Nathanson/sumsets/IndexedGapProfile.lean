import IndexedGap
import ScalarFactor

/-!
# Complete comparison on six points

Every legal pattern through order five is compatible with pure addition.
For unrestricted families one must add 3 and 4 imply 2. For decreasing
families one must add 3 implies 2. The initial segment rule from 5
onwards is identical in the three cases.
-/
set_option autoImplicit false
namespace AbelianSpectra.IndexedGap
open Scalar Nathanson
universe v
variable {X Y : Set Nat} {i h : Nat} {x z a : K} {D : Set K}

def b : K := (8,0)
def c : K := (9,0)

open scoped Classical in
noncomputable def second (Y : Set Nat) : K := if 3∈Y then w else b

noncomputable def pick (Y : Set Nat) : Nat → K
  | 2 => second Y
  | 3 => c
  | 4 => y
  | _ => 0

theorem critical (q : Y⊆upto 5) (u : Below Y i) (l : 1 < i) (m : i∉Y) :
    i=2 ∨ i=3 ∨ i=4 := by
  obtain ⟨j,t,v⟩ := u
  have b : j≤5 := q t
  have e : i≠j := fun s => m (s.symm ▸ t)
  omega

theorem chosen_good (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y) :
    pick Y∈Picks base Y 5 := by
  refine ⟨z,o,fun _ => full_univ _,?_,?_⟩
  · intro i h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    rfl
  intro i u l m
  rcases critical q u l m with rfl|rfl|rfl
  · rw [pair]
    change ¬two (second Y)
    unfold second
    split <;> decide +kernel
  · exact fun g => (show ¬three c by decide +kernel) (triple g)
  exact missing

def Special (Y : Set Nat) (D : Set K) (h : Nat) (x : K) :=
  (1<h ∧ h∉Y ∧ x=pick Y h) ∨ (h=2 ∧ x∈D ∧ x∉Sums base 2)

theorem Special.large (s : Special Y D h x) : 2≤h := by
  rcases s with ⟨l,_⟩|⟨rfl,_⟩ <;> omega

theorem peel (s : Gen (Seed base Y (pick Y)) 2 D h x) :
    x∈Sums base h ∨ ∃ i j a z, i+j=h ∧ Special Y D i a ∧
      Gen (Seed base Y (pick Y)) 2 D j z ∧ a+z=x := by
  induction s with
  | zero => exact .inl (sums_zero _)
  | given g =>
    rcases g with ⟨_,⟨rfl,r⟩|t⟩
    · exact .inl (sum_one.mpr r)
    exact .inr ⟨_,0,_,_,rfl,.inl t,.zero,add_zero _⟩
  | @scalar x p =>
    by_cases r : x∈Sums base 2
    · exact .inl r
    exact .inr ⟨2,0,_,_,rfl,.inr ⟨rfl,p,r⟩,.zero,add_zero _⟩
  | @add i j u v p q a b =>
    rcases a with t|⟨k,l,x,z,h,r,m,rfl⟩
    · rcases b with t'|⟨k,l,x,z,h,r,m,rfl⟩
      · exact .inl (sum_add t t')
      exact .inr ⟨k,l+i,x,z+u,by omega,r,.add m p,by ac_rfl⟩
    exact .inr ⟨k,l+j,x,z+v,by omega,r,.add m q,add_assoc _ _ _ |>.symm⟩

theorem low (s : Gen (Seed base Y (pick Y)) 2 D h x) (l : h≤1) :
    x∈Sums base h := by
  rcases peel s with r|⟨i,j,a,z,t,r,_⟩
  · exact r
  have := r.large
  omega

theorem row_two (s : Gen (Seed base Y (pick Y)) 2 D 2 x) :
    x∈Sums base 2 ∨ Special Y D 2 x := by
  rcases peel s with r|⟨i,j,a,z,t,r,u,rfl⟩
  · exact .inl r
  have := r.large
  obtain ⟨rfl,rfl⟩ : i=2 ∧ j=0 := by omega
  rw [sum_zero.mp (low u (by decide)),add_zero]
  exact .inr r

theorem row_three (s : Gen (Seed base Y (pick Y)) 2 D 3 x) (g : 3∈Y) :
    x∈Sums base 3 ∨ ∃ z∈D, z∉Sums base 2 ∧ ∃ u∈base, z+u=x := by
  rcases peel s with r|⟨i,j,a,z,t,r,u,rfl⟩
  · exact .inl r
  have := r.large
  have l : j≤1 := by omega
  have p : i≠3 := by
    rintro rfl
    rcases r with ⟨_,q,_⟩|⟨q,_⟩
    · exact q g
    omega
  obtain ⟨rfl,rfl⟩ : i=2 ∧ j=1 := by omega
  have zc := sum_one.mp (low u l)
  rcases r with ⟨_,_,rfl⟩|⟨_,m,o⟩
  · rw [show pick Y 2=w from ite_eq_left g]
    exact .inl (iso.absorb _ zc)
  exact .inr ⟨a,m,o,z,zc,rfl⟩

theorem safe_two : ∀ z : K, two z → w+z≠y ∧ b+z≠y := by decide +kernel
theorem safe_one : ∀ j, c+pt j≠y := by decide +kernel

theorem row_four (s : Gen (Seed base Y (pick Y)) 2 D 4 x)
    (d : D⊆Sums base 2) (g : 4∈Y) : x∈Sums base 4 := by
  rcases peel s with r|⟨i,j,a,z,t,r,u,rfl⟩
  · exact r
  apply four
  rcases r with ⟨l,n,rfl⟩|⟨_,p,e⟩
  · have m : i≠4 := fun h => n (h.symm ▸ g)
    rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
    · obtain rfl : j=2 := by omega
      rcases row_two u with p|⟨_,_,rfl⟩|⟨_,p,e⟩
      · have q := safe_two z (pair.mp p)
        change second Y+z≠y
        unfold second
        split
        · exact q.1
        exact q.2
      · change second Y+second Y≠y
        unfold second
        split <;> decide +kernel
      exact (e (d p)).elim
    obtain rfl : j=1 := by omega
    obtain ⟨k,rfl⟩ := sum_one.mp (low u le_rfl)
    exact safe_one k
  exact (e (d p)).elim

theorem pure_clean (q : Y⊆upto 5) (z : 0∉Y) (d : D⊆Sums base 2) :
    Scalar.Clean base Y (Scalar.Rows 2 (Seed base Y (pick Y)) D) := by
  intro i p x r
  have hi : i≤5 := q p
  have lo : i≠0 := fun e => z (e ▸ p)
  rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact low r le_rfl
  · rcases row_two r with a|⟨_,n,_⟩|⟨_,m,_⟩
    · exact a
    · exact (n p).elim
    exact d m
  · rcases row_three r p with a|⟨_,m,n,_⟩
    · exact a
    exact (n (d m)).elim
  · exact row_four r d p
  exact full_univ _

theorem table_clean (q : Y⊆upto 5) (z : 0∉Y) :
    Scalar.Clean base Y (Scalar.Rows 0 (Seed base Y (pick Y)) ∅) := by
  intro i p x s
  exact pure_clean (D:=∅) q z (Set.empty_subset _) i p (Gen.swap s (Set.empty_subset _))

theorem all_free (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y) : FreeTest base 5 Y :=
  ⟨_,chosen_good q z o,table_clean q z⟩

def P : Set K := {z | ∃ i, pt i+pt i=z}
def u : K := (6,0)
def v : K := (10,0)

theorem pm : P⊆multiples K 2 := by
  rintro _ ⟨i,rfl⟩
  exact ⟨pt i,two_nsmul _⟩

theorem ps : P⊆Sums base 2 := by
  rintro _ ⟨i,rfl⟩
  exact sum_add (one_pt i) (one_pt i)

theorem pz : 0∈P := ⟨0,rfl⟩

theorem adequate (q : Y⊆upto 5) (d : D⊆multiples K 2) (p : P⊆D)
    (good : 3∈Y → 2∉Y → w+w∈Sums D 2) : Fits 2 (Seed base Y (pick Y)) D := by
  refine ⟨d,?_⟩
  intro i x t
  have lift (z : K) (r : z∈P) (j : Nat) (l : 1≤j) :
      z∈Sums D j := pad_zero (p pz) (sum_one.mpr (p r)) l
  rw [two_nsmul]
  rcases t with ⟨g,⟨rfl,k,rfl⟩|⟨l,n,rfl⟩⟩
  · exact lift _ ⟨k,rfl⟩ 1 le_rfl
  rcases critical q g l n with rfl|rfl|rfl
  · change second Y+second Y∈_
    unfold second
    split
    next t => exact good t n
    exact lift _ ⟨5,by decide +kernel⟩ _ (by decide)
  · exact lift _ ⟨4,by change pt 4+pt 4=c+c; decide +kernel⟩ _ (by decide)
  exact lift _ ⟨1,by change pt 1+pt 1=y+y; decide +kernel⟩ _ (by decide)

theorem all_chain (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y) (g : 3∈Y → 2∈Y) :
    ChainTest base 2 5 Y :=
  ⟨_,chosen_good q z o,P,⟨0,pz⟩,adequate q pm Set.Subset.rfl (fun l n => (n (g l)).elim),
    pure_clean q z ps⟩

theorem fits_u (q : Y⊆upto 5) : Fits 2 (Seed base Y (pick Y)) (insert u P) := by
  apply adequate q _ (Set.subset_insert _ _)
  · intro _ _
    have g : u∈Sums (insert u P) 1 := sum_one.mpr (.inl rfl)
    have h : 0∈Sums (insert u P) 1 := sum_one.mpr (.inr pz)
    have e := sum_add g h
    rwa [show u+0=w+w by decide +kernel] at e
  rintro _ (rfl|p)
  · exact ⟨w,by decide +kernel⟩
  exact pm p

theorem fits_v (q : Y⊆upto 5) : Fits 2 (Seed base Y (pick Y)) (insert v P) := by
  apply adequate q _ (Set.subset_insert _ _)
  · intro _ _
    have g : v∈Sums (insert v P) 1 := sum_one.mpr (.inl rfl)
    have h : pt 5+pt 5∈Sums (insert v P) 1 := sum_one.mpr (.inr ⟨5,rfl⟩)
    have e := sum_add g h
    rwa [show v+(pt 5+pt 5)=w+w by decide +kernel] at e
  rintro _ (rfl|p)
  · exact ⟨(5,0),by decide +kernel⟩
  exact pm p

theorem one_extra (s : Gen (Seed base Y (pick Y)) 2 (insert a P) 3 x) (g : 3∈Y)
    (r : x∉Sums base 3) : ∃ i, a+pt i=x := by
  obtain ⟨z,t,b,_,⟨i,rfl⟩,rfl⟩ := (row_three s g).resolve_left r
  rcases t with rfl|p
  · exact ⟨i,rfl⟩
  exact (b (ps p)).elim

theorem disjoint : ∀ i j, u+pt i≠v+pt j := by decide +kernel

theorem all_index (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y) (g : 3∈Y → 4∈Y → 2∈Y) :
    IndexTest base 2 5 Y := by
  by_cases s : 3∈Y → 2∈Y
  · exact to_index (all_chain q z o s)
  have t : 3∈Y := Classical.byContradiction fun l => s (fun b => (l b).elim)
  have m : 2∉Y := fun l => s (fun _ => l)
  have n : 4∉Y := fun l => m (g t l)
  refine ⟨_,chosen_good q z o,?_⟩
  intro i p x r
  have h : i≤5 := q p
  have ht : i≠2 := fun e => m (e ▸ p)
  have hf : i≠4 := fun e => n (e ▸ p)
  rcases (show i≤1 ∨ i=3 ∨ i=5 by omega) with a|rfl|rfl
  · exact low (r _ (fits_u q)) a
  · by_contra l
    obtain ⟨a,h⟩ := one_extra (r _ (fits_u q)) t l
    obtain ⟨b,k⟩ := one_extra (r _ (fits_v q)) t l
    exact disjoint a b (h.trans k.symm)
  exact full_univ _

theorem tab_no_double : ∀ x : K, x+x≠w ∧ (two (x+x) → ¬two ((w+w)-(x+x))) :=
  by decide +kernel

theorem chain_forces (p : ChainTest base 2 5 Y) (t : 3∈Y) : 2∈Y := by
  by_contra n
  obtain ⟨r,a,D,_,d,g⟩ := p
  have s (x : K) (l : Gen (Seed base Y r) 2 D 2 x) :
      x∈Sums base 2 ∨ x=w := by
    apply shadow
    intro z b
    exact g 3 t (Gen.add l (.given (seed_first a.2.1 b)))
  have low2 : Below Y 2 := ⟨3,t,by decide⟩
  have seed : r 2∈Seed base Y r 2 := ⟨low2,.inr ⟨by decide,n,rfl⟩⟩
  have eq := (s _ (.given seed)).resolve_left (a.2.2.2.2 _ low2 (by decide) n)
  have ok (x : K) (m : x∈D) : two x := by
    obtain ⟨z,h⟩ := d.1 m
    change (2:Nat) • z=x at h
    rw [two_nsmul] at h
    exact pair.mp ((s x (.scalar m)).resolve_right fun u => (tab_no_double z).1 (h.trans u))
  have m := d.2 2 _ seed
  rw [two_nsmul,eq] at m
  obtain ⟨x,j,z,l,e⟩ := sum_succ.mp m
  obtain ⟨k,h⟩ := d.1 j
  change (2:Nat) • k=x at h
  rw [two_nsmul] at h
  subst x
  apply (tab_no_double k).2 (ok _ j)
  rw [←e,add_sub_cancel_left]
  exact ok z (sum_one.mp l)

theorem images : embed '' multiples K 2 = multiples Ambient 2 := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨embed x,(map_nsmul embed 2 x).symm⟩
  rintro ⟨x,rfl⟩
  obtain ⟨a,t⟩ := embed_doubles x
  exact ⟨_,⟨a,rfl⟩,by change embed ((2:Nat) • a)=2 • x; rw [two_nsmul,two_nsmul,t]⟩

theorem ambient_modulus : Modulus Ambient 2 := by
  have f : (multiples Ambient 2).Finite := by
    rw [←images]
    exact (Set.toFinite _).image embed
  obtain ⟨e,m⟩ := modulus_exists Ambient
  rcases (Nat.dvd_prime Nat.prime_two).mp (m.divides 2 f) with rfl|rfl
  · exact (not_one m rfl).elim
  exact m

theorem reflect : Reflects embed base 2 := by
  rintro x _ ⟨z,p⟩
  exact ⟨z.1,congrArg Prod.fst p⟩

def Legal (X : Set Nat) := 0∉X ∧ 1∈X ∧ InitialTail (fun h => h∈X) 5

theorem valid (t : InitialTail (fun h => h∈X) 5) {r : Nat → K}
    (s : r∈Picks base (X∩upto 5) 5) : Legal X :=
  ⟨fun l => s.1 ⟨l,Nat.zero_le _⟩,s.2.1.1,t⟩

theorem profile_six (X : Set Nat) :
    X∈SumHstar core ↔ Legal X ∧ (3∈X → 2∈X) := by
  rw [core_full.chain ambient_modulus core_finite]
  change (_ ∧ ChainTest (embed '' base) _ _ _) ↔ _
  rw [chain_map embed_inj zero_base reflect]
  constructor
  · rintro ⟨t,p⟩
    exact ⟨valid t p.choose_spec.1,fun h => (chain_forces p ⟨h,show 3≤5 by decide⟩).1⟩
  rintro ⟨⟨z,o,t⟩,g⟩
  exact ⟨t,all_chain Set.inter_subset_right (fun s => z s.1) ⟨o,show 1≤5 by decide⟩
    (fun h => ⟨g h.1,show 2≤5 by decide⟩)⟩

theorem profile_two (Q : Type v) [Infinite Q] (X : Set Nat) :
    X∈SumH Q core ↔ Legal X ∧ (3∈X → 4∈X → 2∈X) := by
  have t := core_full.indexed Q ambient_modulus core_finite X
  unfold core at t
  rw [index_map embed_inj images iso.finite] at t
  constructor
  · intro p
    obtain ⟨g,s⟩ := t.mp p
    refine ⟨valid g s.choose_spec.1,?_⟩
    obtain ⟨L,_,c,rfl⟩ := p
    exact implication embed_inj embed_doubles c
  rintro ⟨⟨z,o,h⟩,g⟩
  exact t.mpr ⟨h,all_index Set.inter_subset_right (fun s => z s.1) ⟨o,show 1≤5 by decide⟩
    (fun a b => ⟨g a.1 b.1,show 2≤5 by decide⟩)⟩

theorem profile_maximal (X : Set Nat) : X∈Scalar.Maximal core 5 ↔ Legal X := by
  change (_ ∧ FreeTest (embed '' base) _ _) ↔ _
  rw [free_map embed_inj]
  refine ⟨fun ⟨t,p⟩ => valid t p.choose_spec.1,?_⟩
  rintro ⟨z,o,h⟩
  exact ⟨h,all_free Set.inter_subset_right (fun s => z s.1) ⟨o,show 1≤5 by decide⟩⟩

theorem strict_both (Q : Type v) [Infinite Q] :
    SumHstar core ⊂ SumH Q core ∧ SumH Q core ⊂ Scalar.Maximal core 5 := by
  refine ⟨⟨?_,?_⟩,strict Q⟩
  · intro X s
    obtain ⟨l,r⟩ := (profile_six X).mp s
    exact (profile_two Q X).mpr ⟨l,fun t _ => r t⟩
  let X : Set Nat := {1,3}
  have t : X∈SumH Q core := by
    apply (profile_two Q X).mpr
    refine ⟨⟨?_,.inl rfl,?_⟩,?_⟩
    · rintro (h|h) <;> cases h
    · rintro i j l h (rfl|rfl) <;> omega
    rintro _ (h|h) <;> cases h
  intro sub
  have a := ((profile_six _).mp (sub t)).2 (.inr rfl)
  rcases a with e|e <;> cases e

#print axioms strict_both
#print axioms profile_six
#print axioms profile_two
#print axioms profile_maximal
end AbelianSpectra.IndexedGap
