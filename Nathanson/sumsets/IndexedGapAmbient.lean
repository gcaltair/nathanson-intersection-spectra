import IndexedGapProfile

/-!
# A six-point configuration in every ambient abelian group

Changing the embedding of (ℤ/20) × (ℤ/2) yields three possibilities.
If the modulus is not 2, or if the embedding gains new doubles inside
the finite group, both problems reach the additive upper bound.
Otherwise the decreasing problem has the restriction 3 implies 2.
The unrestricted problem has the restriction 3 and 4 imply 2 exactly
when all ambient doubles already come from the embedded group.
-/
set_option autoImplicit false
namespace AbelianSpectra.IndexedGap
open Scalar Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {f : K →+ G}
  {Y X : Set Nat} {e h : Nat} {D : Set G} {x z : G} {a : K}

def inside (f : K →+ G) (e : Nat) := Sums (f '' base) e ∩ multiples G e

theorem pure_image (i : Function.Injective f) (q : Y⊆upto 5) (z : 0∉Y) :
    Scalar.Clean (f '' base) Y (Scalar.Rows 0 (Seed (f '' base) Y (f ∘ pick Y)) ∅) := by
  rw [seed_map,←Set.image_empty f,rows_map,clean_map i]
  exact table_clean q z

theorem fits_image (q : Y⊆upto 5) (d : D⊆multiples G e)
    (p : ∀ x∈base, e • f x ∈D)
    (g : ∀ h, 2≤h → h≤4 → e • f (pick Y h) ∈ Sums D h) :
    Fits e (Seed (f '' base) Y (f ∘ pick Y)) D := by
  rw [seed_map]
  refine ⟨d,?_⟩
  rintro h _ ⟨x,⟨l,⟨rfl,t⟩|⟨b,n,rfl⟩⟩,rfl⟩
  · exact sum_one.mpr (p x t)
  have a := critical q l b n
  exact g h b (by omega)

theorem fits_inside (q : Y⊆upto 5)
    (g : ∀ h, 2≤h → h≤4 → e • f (pick Y h) ∈ Sums (inside f e) h) :
    Fits e (Seed (f '' base) Y (f ∘ pick Y)) (inside f e) :=
  fits_image q Set.inter_subset_right (fun x t => ⟨sum_repeat _ ⟨x,t,rfl⟩,_,rfl⟩) g

theorem chain_inside (i : Function.Injective f) (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y)
    (g : ∀ h, 2≤h → h≤4 → e • f (pick Y h) ∈ Sums (inside f e) h) :
    ChainTest (f '' base) e 5 Y := by
  have s := (pick_map i).mpr (chosen_good q z o)
  have n : 0∈f '' base := ⟨0,zero_base,map_zero f⟩
  have r : 0∈inside f e := ⟨pad_zero n (sums_zero _) (Nat.zero_le _),0,nsmul_zero e⟩
  refine ⟨_,s,_,⟨0,r⟩,fits_inside q g,?_⟩
  intro h t x a
  exact pure_image i q z h t (Gen.swap a (fun _ b => Gen.sums (seed_first o) b.1))

theorem lift_pure (f : K →+ G) (p : e • a ∈ Sums base e) : e • f a ∈ inside f e := by
  refine ⟨?_,_,rfl⟩
  rw [sums_map,←map_nsmul]
  exact ⟨_,p,rfl⟩

theorem lift_padding (f : K →+ G) (p : e • a ∈ Sums base e) (l : 1≤h) :
    e • f a ∈ Sums (inside f e) h := by
  have n : 0∈f '' base := ⟨0,zero_base,map_zero f⟩
  have r : 0∈inside f e := ⟨pad_zero n (sums_zero _) (Nat.zero_le _),0,nsmul_zero e⟩
  exact pad_zero r (sum_one.mpr (lift_pure f p)) l

theorem three_sums : ∀ a : K, three a → ∃ j, two (a-pt j) := by decide +kernel

theorem three_exact {a : K} (p : three a) : a∈Sums base 3 := by
  obtain ⟨i,r⟩ := three_sums a p
  have s := sum_add (pair.mpr r) (one_pt i)
  rwa [sub_add_cancel] at s

theorem lift_three (f : K →+ G) (Y : Set Nat) (h : Nat) (l : 2≤h) (m : h≤4) :
    (3:Nat) • f (pick Y h)∈Sums (inside f 3) h := by
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl
  · change (3:Nat) • f (second Y)∈_
    unfold second
    split
    · have a := lift_pure f (a:=pt 1) (e:=3) (three_exact (by decide +kernel))
      have r := lift_pure f (a:=(2,0)) (e:=3) (three_exact (by decide +kernel))
      have p := sum_add (sum_one.mpr a) (sum_one.mpr r)
      rwa [←smul_add,←map_add,show pt 1+((2,0):K)=w by decide +kernel] at p
    exact lift_padding f (three_exact (by decide +kernel)) (by decide)
  · exact lift_padding f (a:=c) (three_exact (by decide +kernel)) (by decide)
  exact lift_padding f (a:=y) (three_exact (by decide +kernel)) (by decide)

theorem lift_four (f : K →+ G) (Y : Set Nat) (h : Nat) (l : 2≤h) (m : h≤4) :
    (4:Nat) • f (pick Y h)∈Sums (inside f 4) h := by
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl
  · change (4:Nat) • f (second Y)∈_
    unfold second
    split <;> exact lift_padding f (four (by decide +kernel)) (by decide)
  · exact lift_padding f (a:=c) (four (by decide +kernel)) (by decide)
  exact lift_padding f (a:=y) (four (by decide +kernel)) (by decide)

/- Each of the three nonzero parity classes contains both terms of a
decomposition of 2w in 2C+2C. -/
set_option maxHeartbeats 1000000 in
theorem parity : ∀ a : K, ∃ t : ZMod 20, a=(t+t,0) ∨
    (two (a+(t+t,0)) ∧ two (w+w-(a+(t+t,0)))) := by decide +kernel

theorem extra_pair (g : ¬Reflects f base 2) :
    (2:Nat) • f w ∈ Sums (inside f 2) 2 := by
  unfold Reflects at g
  push Not at g
  obtain ⟨a,_,⟨k,r⟩,n⟩ := g
  obtain ⟨t,b⟩ := parity a
  have v : ((t,0):K)+(t,0)=(t+t,0) := by rw [Prod.mk_add_mk,zero_add]
  rcases b with b|⟨p,q⟩
  · exact (n ⟨(t,0),(two_nsmul _).trans (v.trans b.symm)⟩).elim
  let z := a+(t+t,0)
  have h : (2:Nat) • (k+f (t,0))=f z := by
    change (2:Nat) • k=f a at r
    rw [smul_add,r,two_nsmul,←map_add,←map_add,v]
  have u : f z ∈inside f 2 :=
    ⟨by rw [sums_map]; exact ⟨_,pair.mpr p,rfl⟩,_,h⟩
  have j : f (w+w-z) ∈inside f 2 := by
    refine ⟨by rw [sums_map]; exact ⟨_,pair.mpr q,rfl⟩,f w-(k+f (t,0)),?_⟩
    change (2:Nat) • _=_
    rw [smul_sub,h,two_nsmul,map_sub,map_add f w w]
  have s := sum_add (sum_one.mpr j) (sum_one.mpr u)
  rwa [←map_add,sub_add_cancel,map_add,←two_nsmul (f w)] at s

theorem lift_two (g : ¬Reflects f base 2) (Y : Set Nat) (h : Nat) (l : 2≤h) (m : h≤4) :
    (2:Nat) • f (pick Y h)∈Sums (inside f 2) h := by
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl
  · change (2:Nat) • f (second Y)∈_
    unfold second
    split
    · exact extra_pair g
    exact lift_padding f (pair.mpr (by decide +kernel)) (by decide)
  · exact lift_padding f (a:=c) (pair.mpr (by decide +kernel)) (by decide)
  exact lift_padding f (a:=y) (pair.mpr (by decide +kernel)) (by decide)

theorem no_restriction [Infinite G] (i : Function.Injective f) (m : Modulus G e)
    (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y)
    (r : e=2 → ¬Reflects f base 2) : ChainTest (f '' base) e 5 Y := by
  have p := not_one m
  have neutral (a : Neutral (f '' base) e) : ChainTest (f '' base) e 5 Y :=
    a.chain.mpr ((free_map i).mpr (all_free q z o))
  rcases (show e=0 ∨ e=2 ∨ e=3 ∨ e=4 ∨ 5≤e by omega) with rfl|rfl|rfl|rfl|u
  · exact neutral (neutral_zero _)
  · exact chain_inside i q z o (lift_two (r rfl) Y)
  · exact chain_inside i q z o (lift_three f Y)
  · exact chain_inside i q z o (lift_four f Y)
  exact neutral ((five.map f).neutral u)

/-- Separate the terms whose scalar labels come from outside the embedded group. -/
theorem split_scalars {U : Nat → Set G} {A B : Set G} (s : Gen U 2 (A∪B) h x) :
    ∃ k j p q, k+2*j=h ∧ Gen U 2 A k p ∧ q∈Sums B j ∧ p+q=x := by
  induction s with
  | zero => exact ⟨0,0,_,_,rfl,.zero,sums_zero _,add_zero _⟩
  | given t => exact ⟨_,0,_,_,rfl,.given t,sums_zero _,add_zero _⟩
  | scalar t =>
    rcases t with t|t
    · exact ⟨2,0,_,_,rfl,.scalar t,sums_zero _,add_zero _⟩
    exact ⟨0,1,_,_,rfl,.zero,sum_one.mpr t,zero_add _⟩
  | add _ _ a b =>
    obtain ⟨k,j,p,q,l,g,t,rfl⟩ := a
    obtain ⟨k',j',p',q',l',g',t',rfl⟩ := b
    exact ⟨k+k',j+j',_,_,by omega,.add g g',sum_add t t',by abel⟩

def outside (f : K →+ G) := multiples G 2 \ Set.range f

theorem enough_outside (t : (outside f).Nonempty) :
    f w+f w∈Sums (f '' P ∪ outside f) 2 := by
  obtain ⟨z,⟨a,g⟩,n⟩ := t
  have p : f w+f w-z∈outside f := by
    constructor
    · refine ⟨f w-a,?_⟩
      change (2:Nat) • a=z at g
      change (2:Nat) • _=_
      rw [smul_sub,g,two_nsmul]
    rintro ⟨x,h⟩
    apply n
    exact ⟨w+w-x,by rw [map_sub,map_add,h,sub_sub_cancel]⟩
  have u : z∈outside f := ⟨⟨a,g⟩,n⟩
  have v : f w+f w-z∈Sums (f '' P ∪ outside f) 1 := sum_one.mpr (.inr p)
  have e := sum_add v (sum_one.mpr (Or.inr u))
  rwa [sub_add_cancel] at e

theorem outside_fits (q : Y⊆upto 5) (t : (outside f).Nonempty) :
    Fits 2 (Seed (f '' base) Y (f ∘ pick Y)) (f '' P ∪ outside f) := by
  have r : 0∈f '' P ∪ outside f := .inl ⟨0,pz,map_zero _⟩
  have s (a : K) (p : a+a∈P) (j : Nat) (l : 1≤j) :
      (2:Nat) • f a∈Sums (f '' P ∪ outside f) j :=
    pad_zero r (sum_one.mpr (.inl ⟨_,p,(map_add f a a).trans (two_nsmul (f a)).symm⟩)) l
  apply fits_image q
  · rintro _ (⟨x,g,rfl⟩|o)
    · obtain ⟨a,h⟩ := pm g
      exact ⟨f a,(map_nsmul f 2 a).symm.trans (congrArg f h)⟩
    exact o.1
  · rintro _ ⟨i,rfl⟩
    exact sum_one.mp (s _ ⟨i,rfl⟩ 1 le_rfl)
  intro h l u
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl
  · change (2:Nat) • f (second Y)∈_
    unfold second
    split
    · rw [two_nsmul]
      exact enough_outside t
    exact s b ⟨5,by decide +kernel⟩ _ (by decide)
  · exact s c ⟨4,by decide +kernel⟩ _ (by decide)
  exact s y ⟨1,by decide +kernel⟩ _ (by decide)

theorem outside_pair (r : z∈Sums (outside f) 2) : z∈multiples G 2 := by
  obtain ⟨_,⟨⟨x,rfl⟩,_⟩,b,p,rfl⟩ := sum_succ.mp r
  obtain ⟨y,rfl⟩ := (sum_one.mp p).1
  exact ⟨x+y,smul_add _ _ _⟩

theorem outside_index (i : Function.Injective f) (q : Y⊆upto 5) (z : 0∉Y) (o : 1∈Y)
    (r : Reflects f base 2) (t : (outside f).Nonempty) :
    IndexTest (f '' base) 2 5 Y := by
  refine ⟨_,(pick_map i).mpr (chosen_good q z o),?_⟩
  intro h l x s
  have b : h≤5 := q l
  have g := s _ (outside_fits q t)
  rw [seed_map] at s g
  have a : x ∈ Scalar.Rows 2 (fun j => f '' Seed base Y (pick Y) j) (f '' multiples K 2) h :=
    s _ (map_fits f (maximal 2 (seed_input iso.finite)))
  rw [rows_map] at a
  obtain ⟨u,_,rfl⟩ := a
  apply (membership i).mpr
  obtain ⟨k,j,d,p,eq,v,m,e⟩ := split_scalars g
  change d∈Scalar.Rows 2 (fun j => f '' Seed base Y (pick Y) j) (f '' P) k at v
  rw [rows_map] at v
  obtain ⟨d,a,rfl⟩ := v
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · have y : k=h := by omega
    subst k
    rw [sum_zero.mp m,add_zero] at e
    exact i e ▸ pure_clean q z ps h l a
  · apply False.elim
    apply (sum_one.mp m).2
    exact ⟨u-d,by rw [map_sub,←e,add_sub_cancel_left]⟩
  rcases (show h=4 ∨ h=5 by omega) with rfl|rfl
  · obtain rfl : k=0 := by omega
    rw [sum_zero.mp (low a (by decide)),map_zero,zero_add] at e
    subst p
    obtain ⟨w,g⟩ := r u ⟨5,full_univ _⟩ (outside_pair m)
    apply four
    intro v
    change (2:Nat) • w=u at g
    rw [two_nsmul,v] at g
    exact (show ∀ d : K, d+d≠y by decide +kernel) w g
  exact full_univ _

theorem image_equal (r : Reflects f base 2) (t : ¬(outside f).Nonempty) :
    f '' multiples K 2=multiples G 2 := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨f a,(map_nsmul f 2 a).symm⟩
  intro p
  have a : x∈Set.range f := Classical.byContradiction fun g => t ⟨x,p,g⟩
  obtain ⟨z,rfl⟩ := a
  exact ⟨_,r z ⟨5,full_univ _⟩ p,rfl⟩

theorem same_modulus (m : Modulus G e) (n : Modulus G 2) : e=2 :=
  Nat.dvd_antisymm (m.divides _ n.finite) (n.divides _ m.finite)

def Restricted (f : K →+ G) := Modulus G 2 ∧ Reflects f base 2

def Closed (f : K →+ G) := Modulus G 2 ∧ f '' multiples K 2 = multiples G 2

theorem ambient_legal (i : Function.Injective f) (t : InitialTail (fun h => h∈X) 5)
    (s : IndexTest (f '' base) e 5 (X∩upto 5)) : Legal X :=
  valid t ((free_map i).mp (to_free s)).choose_spec.1

theorem all_embeddings_six [Infinite G] (i : Function.Injective f) (X : Set Nat) :
    X∈SumHstar (f '' base) ↔ Legal X ∧ (Restricted f → 3∈X → 2∈X) := by
  obtain ⟨e,m⟩ := modulus_exists G
  rw [(five.map f).chain m (iso.finite.image f)]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨ambient_legal i a (to_index b),?_⟩
    rintro ⟨n,r⟩ t
    obtain rfl := same_modulus m n
    exact (chain_forces ((chain_map i zero_base r).mp b) ⟨t,show 3≤5 by decide⟩).1
  rintro ⟨⟨z,o,a⟩,g⟩
  refine ⟨a,?_⟩
  by_cases b : Restricted f
  · obtain rfl := same_modulus m b.1
    exact (chain_map i zero_base b.2).mpr (all_chain Set.inter_subset_right
      (fun p => z p.1) ⟨o,show 1≤5 by decide⟩ (fun h => ⟨g b h.1,show 2≤5 by decide⟩))
  apply no_restriction i m Set.inter_subset_right (fun p => z p.1) ⟨o,show 1≤5 by decide⟩
  rintro rfl r
  exact b ⟨m,r⟩

theorem all_embeddings_two [Infinite G] (Q : Type v) [Infinite Q]
    (i : Function.Injective f) (X : Set Nat) :
    X∈SumH Q (f '' base) ↔ Legal X ∧ (Closed f → 3∈X → 4∈X → 2∈X) := by
  obtain ⟨e,m⟩ := modulus_exists G
  have s := (five.map f).indexed Q m (iso.finite.image f) X
  constructor
  · intro p
    obtain ⟨a,b⟩ := s.mp p
    refine ⟨ambient_legal i a b,?_⟩
    rintro ⟨_,t⟩
    obtain ⟨L,_,c,rfl⟩ := p
    apply implication i _ c
    intro x
    have l : x+x∈f '' multiples K 2 := by rw [t]; exact ⟨x,two_nsmul _⟩
    obtain ⟨_,⟨u,rfl⟩,v⟩ := l
    exact ⟨u,by rw [←two_nsmul u]; exact v.symm⟩
  rintro ⟨⟨z,o,a⟩,g⟩
  refine s.mpr ⟨a,?_⟩
  by_cases b : Restricted f
  · obtain rfl := same_modulus m b.1
    by_cases t : (outside f).Nonempty
    · exact outside_index i Set.inter_subset_right (fun p => z p.1) ⟨o,show 1≤5 by decide⟩ b.2 t
    have r := image_equal b.2 t
    exact (index_map i r iso.finite).mpr (all_index Set.inter_subset_right
      (fun p => z p.1) ⟨o,show 1≤5 by decide⟩ (fun u v => ⟨g ⟨m,r⟩ u.1 v.1,show 2≤5 by decide⟩))
  apply to_index
  apply no_restriction i m Set.inter_subset_right (fun p => z p.1) ⟨o,show 1≤5 by decide⟩
  rintro rfl r
  exact b ⟨m,r⟩

theorem all_embeddings_maximal (i : Function.Injective f) (X : Set Nat) :
    X∈Scalar.Maximal (f '' base) 5 ↔ Legal X := by
  change (_ ∧ FreeTest _ _ _) ↔ _
  rw [free_map i]
  refine ⟨fun ⟨t,p⟩ => valid t p.choose_spec.1,?_⟩
  rintro ⟨z,o,h⟩
  exact ⟨h,all_free Set.inter_subset_right (fun s => z s.1) ⟨o,show 1≤5 by decide⟩⟩

section
variable (T : Type u) [AddCommGroup T] [Finite T]

abbrev extended : K →+ Ambient × T := (Scalar.embed Ambient T).comp embed

omit [Finite T] in
theorem ext_inj : Function.Injective (extended T) := (Scalar.embed_inj Ambient T).comp embed_inj

theorem ext_restrict : Restricted (extended T) := by
  refine ⟨modulus_product T ambient_modulus,?_⟩
  rintro a l ⟨x,h⟩
  exact reflect a l ⟨x.1,congrArg Prod.fst h⟩

theorem ext_closed : Closed (extended T) ↔ ∀ x : T, x+x=0 := by
  constructor
  · rintro ⟨_,t⟩ x
    have g : (0,x)+(0,x)∈extended T '' multiples K 2 := by
      rw [t]
      exact ⟨(0,x),two_nsmul _⟩
    obtain ⟨a,_,e⟩ := g
    exact congrArg Prod.snd e.symm
  intro s
  refine ⟨modulus_product T ambient_modulus,?_⟩
  ext z
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,(map_nsmul _ _ _).symm⟩
  rintro ⟨a,rfl⟩
  obtain ⟨b,t⟩ := embed_doubles a.1
  exact ⟨_,⟨b,rfl⟩,by
    change extended T ((2:Nat) • b)=(2:Nat) • a
    rw [two_nsmul,two_nsmul]
    exact Prod.ext t.symm (s _).symm⟩

theorem factor (Q : Type v) [Infinite Q] (X : Set Nat) :
    (X∈SumH Q (extended T '' base) ↔ Legal X ∧
      ((∀ x : T, x+x=0) → 3∈X → 4∈X → 2∈X)) ∧
    (X∈SumHstar (extended T '' base) ↔ Legal X ∧ (3∈X → 2∈X)) := by
  rw [all_embeddings_two Q (ext_inj T),all_embeddings_six (ext_inj T),ext_closed]
  simp only [ext_restrict T,true_implies,and_self]
end

theorem three_suffices (Q : Type v) [Infinite Q] :
    SumH Q (extended (ZMod 3) '' base)=Scalar.Maximal core 5 ∧
      SumHstar (extended (ZMod 3) '' base)=SumHstar core := by
  constructor <;> ext X
  · rw [(factor (ZMod 3) Q X).1,profile_maximal]
    have n : ¬(∀ x : ZMod 3, x+x=0) := by decide +kernel
    exact ⟨And.left,fun a => ⟨a,fun r => (n r).elim⟩⟩
  rw [(factor (ZMod 3) Q X).2,profile_six]

#print axioms all_embeddings_maximal
#print axioms all_embeddings_two
#print axioms all_embeddings_six
#print axioms factor
#print axioms three_suffices
end AbelianSpectra.IndexedGap
