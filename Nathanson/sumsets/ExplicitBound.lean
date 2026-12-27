import IndexedFiniteCore

/-!
# An explicit cutoff in the positive finite-image case

Let e > 0 be the least positive finite-image scalar and E = e • G.
For a finite core C containing zero the bound

    max 2 (max e ((|C|-1)*(e-1) + e*(|E|-1)))

works both for the indexed test and for the decreasing test.  The key
estimate is a uniform bound for sums of C and an arbitrary D ⊆ E, when
the elements of D have cost e.  All sizes below are finite-set sizes.
-/

set_option autoImplicit false
namespace AbelianSpectra.Explicit
open Indexed
universe u v

section
variable {G : Type u} [AddCommGroup G] {C D A F : Set G} {e n : Nat} {x : G}

theorem sum_in_image (sub : D ⊆ multiples G e) (p : x ∈ Sums D n) :
    x ∈ multiples G e := by
  induction n generalizing x with
  | zero => exact ⟨0,(nsmul_zero e).trans (sum_zero.mp p).symm⟩
  | succ n ih =>
    obtain ⟨a,h,b,k,rfl⟩ := sum_succ.mp p
    obtain ⟨u,rfl⟩ := sub h
    obtain ⟨v,rfl⟩ := ih k
    exact ⟨u+v,nsmul_add _ _ _⟩

theorem span_of_stop (z : 0 ∈ D) (stop : Sums D (n+1) ⊆ Sums D n) :
    Span D ⊆ Sums D n := by
  rintro x ⟨k,p⟩
  induction k generalizing x with
  | zero => exact pad_zero z p (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨a,u,b,v,rfl⟩ := sum_succ.mp p
    exact stop (sum_succ.mpr ⟨a,u,b,ih v,rfl⟩)

theorem step (f : D.Finite) (z : 0 ∈ D) (p : ¬ Span D ⊆ Sums D n) :
    (sums_finite f n).toFinset.card < (sums_finite f (n+1)).toFinset.card := by
  apply Finset.card_lt_card
  exact ⟨fun _ w => (sums_finite f _).mem_toFinset.mpr
    (pad_zero z ((sums_finite f n).mem_toFinset.mp w) (Nat.le_succ n)),
    fun h => p (span_of_stop z (fun _ w => (sums_finite f _).mem_toFinset.mp
      (h ((sums_finite f _).mem_toFinset.mpr w))))⟩

/-- The size increases strictly at each step before the span is reached. -/
theorem growing (f : D.Finite) (z : 0 ∈ D) (p : ¬ Span D ⊆ Sums D n) :
    n+2 ≤ (sums_finite f (n+1)).toFinset.card := by
  induction n with
  | zero =>
    have pos : 0 < (sums_finite f 0).toFinset.card :=
      Finset.card_pos.mpr ⟨0,(sums_finite f 0).mem_toFinset.mpr (sums_zero _)⟩
    exact Nat.lt_of_le_of_lt pos (step f z p)
  | succ n ih =>
    have a := ih fun t => p fun _ h => pad_zero z (t h) (Nat.le_succ n)
    exact Nat.lt_of_le_of_lt a (step f z p)

/-- A subset of the finite image containing zero generates its span
in at most |E|-1 steps. -/
theorem short_span (m : Modulus G e) (z : 0 ∈ D) (sub : D ⊆ multiples G e) :
    Span D ⊆ Sums D (m.finite.toFinset.card-1) := by
  by_contra no
  have f := m.finite.subset sub
  have a := growing f z no
  have l : (sums_finite f (m.finite.toFinset.card-1+1)).toFinset.card ≤
      m.finite.toFinset.card := by
    apply Finset.card_le_card
    exact fun _ p => m.finite.mem_toFinset.mpr (sum_in_image sub
      ((sums_finite f _).mem_toFinset.mp p))
  omega

omit [AddCommGroup G] in
theorem card_insert {a : G} (f : F.Finite) (out : a ∉ F) :
    (f.insert a).toFinset.card = f.toFinset.card + 1 := by
  classical
  rw [Set.Finite.toFinset_insert,Finset.card_insert_of_notMem]
  exact fun p => out (f.mem_toFinset.mp p)

theorem erase_zero (f : C.Finite) (z : 0 ∈ C) :
    (f.sdiff (t:={0})).toFinset.card = f.toFinset.card - 1 := by
  classical
  have h : (f.sdiff (t:={0})).toFinset = f.toFinset.erase 0 := by
    ext a
    simp only [Set.Finite.mem_toFinset,Finset.mem_erase,Set.mem_sdiff,Set.mem_singleton_iff]
    exact and_comm
  rw [h,Finset.card_erase_of_mem (f.mem_toFinset.mpr z)]

/-- Reduce the multiplicity of every letter of F modulo e.
The remaining complete blocks lie in the span of D. -/
theorem with_letters (m : Modulus G e) (ep : 0 < e) (az : 0 ∈ A)
    (z : 0 ∈ D) (sub : D ⊆ multiples G e) (cost : D ⊆ Sums A e)
    (f : F.Finite) (inc : F ⊆ A) (image : ∀ a ∈ F, e • a ∈ D) :
    Span (F ∪ D) ⊆ Sums A (f.toFinset.card*(e-1)+e*(m.finite.toFinset.card-1)) := by
  classical
  induction F, f using Set.Finite.induction_on with
  | empty =>
    rw [Set.empty_union,Set.Finite.toFinset_empty,Finset.card_empty,Nat.zero_mul,Nat.zero_add]
    intro x p
    exact weighted ep az Set.Subset.rfl cost
      (sum_mono (short_span m z sub p) Set.subset_union_right)
  | @insert a F out f ih =>
    have left : F ⊆ insert a F := fun _ v => .inr v
    have g := ih (Set.Subset.trans left inc) (fun b p => image b (left p))
    rintro x ⟨h,w⟩
    have q : x ∈ Sums ({a} ∪ (F ∪ D)) h := by
      apply sum_mono w
      rintro y ((t|t)|t)
      · exact .inl t
      · exact .inr (.inl t)
      · exact .inr (.inr t)
    obtain ⟨i,j,u,v,_,rfl,p,r⟩ := sum_split q
    have va : e • a ∈ D := image a (.inl rfl)
    have high : (i/e) • (e • a) + v ∈ Span (F ∪ D) :=
      span_add ⟨_,sum_repeat (i/e) (.inr va)⟩ ⟨j,r⟩
    have low : (i%e) • a ∈ Sums A (e-1) :=
      pad_zero az (sum_repeat _ (inc (.inl rfl))) (by have := Nat.mod_lt i ep; omega)
    have eq : u+v = (i%e) • a + ((i/e) • (e • a) + v) := by
      rw [sum_singleton p,← add_assoc,← mul_nsmul,← add_nsmul,Nat.mod_add_div]
    rw [eq,card_insert f out,Nat.succ_mul,add_comm _ (e-1),add_assoc]
    exact sum_add low (g high)

/-- The weighted bound before imposing the harmless lower bounds 2 and e. -/
theorem saturation (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (z : 0 ∈ C) :
    Saturated C e ((f.toFinset.card-1)*(e-1) + e*(m.finite.toFinset.card-1)) := by
  intro D sub A inc cost
  let B := D ∪ Compression.Image e C
  have img : ∀ a ∈ C, e • a ∈ B := fun a q => .inr ⟨a,q,rfl⟩
  have bz : 0 ∈ B := by simpa only [nsmul_zero] using img 0 z
  have bs : B ⊆ multiples G e :=
    Set.union_subset sub (Compression.image_subset C e)
  have bc : B ⊆ Sums A e := by
    rintro _ (p|⟨a,p,rfl⟩)
    · exact cost p
    · exact sum_repeat _ (inc p)
  have r := with_letters m ep (inc z) bz bs bc (f.sdiff (t:={0}))
    (fun _ q => inc q.1) (fun _ q => img _ q.1)
  rw [erase_zero f z] at r
  apply Set.Subset.trans _ r
  intro y yspan
  refine span_mono ?_ yspan
  rintro a (p|p)
  · by_cases a0 : a=0
    · exact .inr (a0.symm ▸ bz)
    · exact .inl ⟨p,a0⟩
  · exact .inr (.inl p)

def bound (e coreSize imageSize : Nat) : Nat :=
  max 2 (max e ((coreSize-1)*(e-1) + e*(imageSize-1)))

theorem recover_of_saturation (z : 0 ∈ C) (s : Saturated C e n) {h : Nat}
    (hn : n ≤ h) (p : ∀ y ∈ C, x+y ∈ Sums C (h+1)) : x ∈ Sums C h := by
  have w : x ∈ Sums C (h+1) := by simpa only [add_zero] using p 0 z
  have w' : x ∈ Span (C ∪ ∅) := ⟨h+1,sum_mono w Set.subset_union_left⟩
  exact pad_zero z (s ∅ (Set.empty_subset _) C Set.Subset.rfl (Set.empty_subset _) w') hn

/-- The recovery estimate by itself does not require a lower bound of e. -/
theorem recovery (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (z : 0 ∈ C) {h : Nat}
    (hn : (f.toFinset.card-1)*(e-1) + e*(m.finite.toFinset.card-1) ≤ h)
    (p : ∀ y ∈ C, x+y ∈ Sums C (h+1)) : x ∈ Sums C h :=
  recover_of_saturation z (saturation m ep f z) hn p

/-- For every finite centered core, the same explicit number works in
the two tests. No recovery bound needs to be supplied in this case. -/
theorem explicit_bound (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (z : 0 ∈ C) :
    Cutoff C e (bound e f.toFinset.card m.finite.toFinset.card) ∧
      Saturated C e (bound e f.toFinset.card m.finite.toFinset.card) := by
  let N := bound e f.toFinset.card m.finite.toFinset.card
  have sat : Saturated C e N := by
    intro D sub B inc cost y p
    exact pad_zero (inc z) (saturation m ep f z D sub B inc cost p)
      (Nat.le_trans (le_max_right _ _) (le_max_right _ _))
  exact ⟨⟨le_max_left _ _,Nat.le_trans (le_max_left _ _) (le_max_right _ _),
    fun _ hn _ p => recover_of_saturation z sat hn p⟩,sat⟩

theorem shift_card (f : C.Finite) (t : G) :
    (shift_finite f t).toFinset.card = f.toFinset.card := by
  apply Finset.card_bij (fun a _ => a-t)
  · exact fun _ p => f.mem_toFinset.mpr ((shift_finite f t).mem_toFinset.mp p)
  · exact fun _ _ _ _ p => sub_left_inj.mp p
  · intro b p
    refine ⟨b+t,(shift_finite f t).mem_toFinset.mpr ?_,add_sub_cancel_right _ _⟩
    change b+t-t ∈ C
    rw [add_sub_cancel_right]
    exact f.mem_toFinset.mp p

theorem shifted_recovery (m : Modulus G e) (ep : 0 < e) (f : C.Finite) {a : G}
    (aC : a ∈ C) {h : Nat}
    (hn : (f.toFinset.card-1)*(e-1) + e*(m.finite.toFinset.card-1) ≤ h)
    (p : ∀ y ∈ C, x+y ∈ Sums C (h+1)) : x ∈ Sums C h := by
  have h' : ((shift_finite f (-a)).toFinset.card-1)*(e-1) +
      e*(m.finite.toFinset.card-1) ≤ h := by rw [shift_card]; exact hn
  have v : x + h • (-a) ∈ Sums (Shift C (-a)) h := by
    apply recovery m ep (shift_finite f _) (center aC) h'
    intro y q
    apply (shift_sum (-a)).mpr
    rw [succ_nsmul,
      show x + h • (-a) + y - (h • (-a) + -a) = x + (y - -a) by abel]
    exact p _ q
  have w := (shift_sum (-a)).mp v
  rwa [add_sub_cancel_right] at w

open ProductIntersections in
/-- Beyond the sharp threshold L, every failure at a positive order is
permanent. The family can be arbitrary and the core need not contain zero. -/
theorem permanent {Q : Type v} {P : Q → Family G} {X : Nat → Prop}
    (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (b : C.Nonempty)
    (r : General.Realizes (additive G).op (fun z => z ∈ C) X P)
    {h j : Nat} (pos : 0 < h)
    (hn : (f.toFinset.card-1)*(e-1) + e*(m.finite.toFinset.card-1) ≤ h)
    (hj : h ≤ j) (bad : ¬ X h) : ¬ X j := by
  obtain ⟨a,u⟩ := b
  have step : ∀ k, h ≤ k → ¬ X k → ¬ X (k+1) := by
    intro k l no yes
    have kp : 0 < k := by omega
    obtain ⟨y,out,all⟩ := r.bad ⟨kp,no⟩
    apply out
    apply (word_iff kp).mpr
    apply shifted_recovery m ep f u (Nat.le_trans hn l)
    intro z g
    exact (word_iff (by omega : 0 < k+1)).mp
      ((((r.orders _).mp yes).2 _).mpr fun q => (all q).snoc ((r.core _).mp g q))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact bad
  | succ i ih => exact step (h+i) (Nat.le_add_right h i) (ih (Nat.le_add_right h i))

open ProductIntersections in
/-- Center at any prescribed a. The same numeric bound and spare letter
work for every target set and every infinite index type. -/
theorem explicit_tests [Infinite G] {a : G} (m : Modulus G e) (ep : 0 < e)
    (f : C.Finite) (aC : a ∈ C) :
    let N := bound e f.toFinset.card m.finite.toFinset.card
    let B := Shift C (-a)
    ∃ b : G, e • b = 0 ∧ b ∉ Sums B N ∧
      (∀ Y : Set Nat, InFamily (additive G) (fun z => z ∈ C) (fun h => h ∈ Y) ↔
        0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
        Y ∩ upto N ∈ Patterns B e N b) ∧
      (∀ Q : Type v, General.InfiniteType Q → ∀ Y : Set Nat,
        General.InFamily Q (additive G) (fun z => z ∈ C) (fun h => h ∈ Y) ↔
        0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
        Y ∩ upto N ∈ Multi B e N b) := by
  intro N B
  have t := explicit_bound m ep (shift_finite f (-a)) (center aC)
  rw [shift_card f (-a)] at t
  obtain ⟨b,eb,out⟩ := kernel_spare m (shift_finite f (-a)) N
  refine ⟨b,eb,out,?_,fun _ inf Y => positive_case f aC m ep t.1 t.2 eb out inf Y⟩
  intro Y
  rw [pattern_iff t.1 (center aC) b Y]
  exact prescribed_iff f aC m t.1 eb out

end

#print axioms short_span
#print axioms with_letters
#print axioms saturation
#print axioms recovery
#print axioms permanent
#print axioms explicit_bound
#print axioms explicit_tests

end AbelianSpectra.Explicit
