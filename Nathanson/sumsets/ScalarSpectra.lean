import ScalarClosure
import AdditiveOriginal

/-!
# Direct witness tests for every fixed finite core

The same witness function is used in all the finite tests in E.
No auxiliary tables and no sets of letters are quantified over.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open scoped Pointwise
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v}
  {U T : Nat → Set G} {e h k : Nat} {D C : Set G} {x y : G} {A : Q → Set G}
  {X : Set Nat} {w : Nat → G}

theorem sums_mathlib (C : Set G) (h : Nat) : Sums C h = h • C := by
  induction h with
  | zero =>
    rw [zero_nsmul]
    exact Set.ext fun x => sum_zero.trans Set.mem_zero.symm
  | succ n ih =>
    rw [succ_nsmul,←ih,add_comm (Sums C n) C]
    exact Set.ext fun _ => sum_succ.trans Set.mem_add.symm

theorem common_eq (A : Q → Set G) (h : Nat) : Common A h = ⋂ q, h • A q := by
  ext x
  simp only [Common,Set.mem_ofPred_eq,Set.mem_iInter,sums_mathlib]

theorem common_one (A : Q → Set G) : Common A 1 = ⋂ q, A q := by
  rw [common_eq]
  simp only [one_nsmul]

theorem spectrum_iff (a : (⋂ q, A q)=C) (h : Nat) :
    h ∈ Nathanson.SumSpectrum A ↔ 0<h ∧ Common A h ⊆ Sums C h := by
  change (0<h ∧ h • (⋂ q, A q) = ⋂ q, h • A q) ↔ _
  rw [a,←common_eq,←sums_mathlib]
  have low : Sums C h ⊆ Common A h :=
    fun _ t q => sum_mono t (fun _ r => Set.mem_iInter.mp (a.symm ▸ r) q)
  exact and_congr_right fun _ => ⟨fun p => p.symm.subset,Set.Subset.antisymm low⟩

omit [AddCommGroup G] in
theorem as_chain {L : Nat → Set G} (s : Strict L) : Nathanson.Chain L := by
  refine ⟨fun i => (s i).1,(Nathanson.change_iff _).mpr fun n => ⟨n,le_rfl,?_⟩⟩
  exact fun h => Nat.succ_ne_self n (strict_inj s h)

def Requests (C : Set G) (X : Set Nat) (w : Nat → G) (h : Nat) : Set G :=
  {x | (h=1 ∧ x∈C) ∨ (1<h ∧ h∉X ∧ x=w h)}

structure Choice (C : Set G) (X : Set Nat) (w : Nat → G) : Prop where
  zero : 0 ∉ X
  one : 1 ∈ X
  outside : ∀ h, 1<h → h ∉ X → w h ∉ Sums C h

def Clean (C : Set G) (X : Set Nat) (T : Nat → Set G) := ∀ h ∈ X, T h ⊆ Sums C h

omit [AddCommGroup G] in
theorem requests_one : Requests C X w 1 = C := by ext z; simp [Requests]

theorem requests_input (f : C.Finite) (X : Set Nat) (w : Nat → G) :
    Input (Requests C X w) := by
  refine ⟨fun h => (f.union (Set.finite_singleton (w h))).subset ?_,?_⟩
  · intro z p
    exact p.imp And.right fun a => a.2.2
  rintro x (⟨h,_⟩|⟨h,_⟩) <;> omega

theorem required (a : (⋂ q, A q)=C) (r : Nathanson.SumSpectrum A=X) :
    ∃ w, Choice C X w ∧ Meets A (Requests C X w) ∧ Clean C X (Common A) := by
  have s (h : Nat) : h∈X ↔ 0<h ∧ Common A h ⊆ Sums C h := by
    rw [←r,spectrum_iff a]
  have need (h : Nat) : ∃ x : G, 1<h → h∉X → x ∈ Common A h ∧ x ∉ Sums C h := by
    by_cases b : 1<h ∧ h∉X
    · have no : ¬Common A h ⊆ Sums C h := fun u => b.2 ((s h).mpr ⟨by omega,u⟩)
      obtain ⟨x,p,v⟩ := Set.not_subset.mp no
      exact ⟨x,fun _ _ => ⟨p,v⟩⟩
    exact ⟨0,fun t v => False.elim (b ⟨t,v⟩)⟩
  let w h := (need h).choose
  have one : Common A 1 = C := (common_one A).trans a
  refine ⟨w,⟨fun t => Nat.lt_irrefl 0 ((s 0).mp t).1,
    (s 1).mpr ⟨Nat.zero_lt_one,?_⟩,fun h i n => ((need h).choose_spec i n).2⟩,
    ?_,fun h g => ((s h).mp g).2⟩
  · rw [one]
    exact fun _ r => sum_one.mpr r
  rintro h x (⟨rfl,t⟩|⟨i,n,rfl⟩)
  · rwa [one]
  exact ((need h).choose_spec i n).1

theorem restored (p : Choice C X w) (r : Meets A (Requests C X w))
    (s : Clean C X (Common A)) :
    (⋂ q, A q)=C ∧ Nathanson.SumSpectrum A=X := by
  have a : (⋂ q, A q)=C := by
    rw [←common_one]
    refine Set.Subset.antisymm (fun _ t => sum_one.mp (s 1 p.one t)) ?_
    simpa only [requests_one] using r 1
  refine ⟨a,Set.ext fun h => ?_⟩
  rw [spectrum_iff a]
  constructor
  · rintro ⟨g,t⟩
    apply Classical.byContradiction
    intro no
    have l : 1<h := by
      have n : h≠1 := fun v => no (v ▸ p.one)
      omega
    exact p.outside h l no (t (r h (.inr ⟨l,no,rfl⟩)))
  · intro t
    exact ⟨Nat.pos_of_ne_zero fun v => p.zero (v ▸ t),s h t⟩

/-- The indexed problem has a universal scalar test, independent of Q. -/
theorem problem_two [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e)
    (f : C.Finite) (X : Set Nat) :
    X ∈ Nathanson.SumH Q C ↔ ∃ w, Choice C X w ∧
      Clean C X (Forced e (Requests C X w)) := by
  constructor
  · rintro ⟨A,_,a,r⟩
    obtain ⟨w,t,g,v⟩ := required a r
    exact ⟨w,t,fun k l _ z => v k l (forced_lower e g k z)⟩
  · rintro ⟨w,p,v⟩
    obtain ⟨A,g,t⟩ := attain Q m (requests_input f X w)
    exact ⟨A,g,restored p (fun k => by rw [t]; exact given_forced e k) (by rwa [t])⟩

/-- For decreasing families one D must work for every successful row. -/
theorem problem_six [Infinite G] (m : Modulus G e) (f : C.Finite) (X : Set Nat) :
    X ∈ Nathanson.SumHstar C ↔ ∃ w, Choice C X w ∧ ∃ D : Set G,
      D.Nonempty ∧ Fits e (Requests C X w) D ∧ Clean C X (Rows e (Requests C X w) D) := by
  constructor
  · rintro ⟨L,s,a,r⟩
    obtain ⟨w,t,g,v⟩ := required a r
    have lc := (Nathanson.chain_iff L).mp s
    have dec := (ProductIntersections.original_chain.mp lc).1
    obtain ⟨D,d,F,b⟩ := chain_lower m g (fun i j l _ u => dec i j l _ u) lc.1
    exact ⟨w,t,D,d,F,fun k l _ z => v k l (b k z)⟩
  · rintro ⟨w,p,D,d,F,b⟩
    obtain ⟨L,s,t⟩ := attain_chain m (requests_input f X w) F d
    exact ⟨L,as_chain s,restored p (fun k => by rw [t]; exact fun _ z => Gen.given z)
      (by rwa [t])⟩

theorem fixed_rows [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e) (p : Input U) :
    (∃ A : Q → Set G, (Set.range A).Infinite ∧ ∀ h : Nat, (⋂ q, h • A q) = U h) ↔
      Forced e U = U := by
  rw [←indexed_rows Q m p]
  exact exists_congr fun A => and_congr_right fun _ => by
    simp only [←common_eq,funext_iff]

#print axioms problem_two
#print axioms problem_six
#print axioms fixed_rows
end AbelianSpectra.Scalar
