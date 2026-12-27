import ScalarSpectra
import IndexedFiniteCore
import Mathlib.Data.Fintype.Pi

/-!
# A finite prefix test without a search over additive tables

With 0 ∈ C, for each failure below a tested success one picks a value
in NC outside the corresponding sumset. No other choices of values are
needed. The failed orders after the last tested success are automatic.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v}
  {U V : Nat → Set G} {e h k N : Nat} {D C : Set G} {x : G} {A : Q → Set G}
  {Y : Set Nat} {w : Nat → G}

def Below (Y : Set Nat) (h : Nat) := ∃ k ∈ Y, h≤k
def Seed (C : Set G) (Y : Set Nat) (w : Nat → G) (h : Nat) : Set G :=
  {x | Below Y h ∧ x ∈ Requests C Y w h}

def Picks (C : Set G) (Y : Set Nat) (N : Nat) : Set (Nat → G) :=
  {w | 0∉Y ∧ 1∈Y ∧ (∀ h, w h ∈ Sums C N) ∧ (∀ h, N<h → w h = 0) ∧
    ∀ h, Below Y h → 1<h → h∉Y → w h ∉ Sums C h}

def IndexTest (C : Set G) (e N : Nat) (Y : Set Nat) :=
  ∃ w ∈ Picks C Y N, Clean C Y (Forced e (Seed C Y w))

def ChainTest (C : Set G) (e N : Nat) (Y : Set Nat) :=
  ∃ w ∈ Picks C Y N, ∃ D : Set G, D.Nonempty ∧ Fits e (Seed C Y w) D ∧
    Clean C Y (Rows e (Seed C Y w) D)


theorem Below.down (b : Below Y k) (l : h ≤ k) : Below Y h := by
  obtain ⟨i,t,a⟩ := b
  exact ⟨i,t,l.trans a⟩

theorem seed_input (f : C.Finite) : Input (Seed C Y w) :=
  ⟨fun i => ((requests_input f Y w).finite i).subset (fun _ s => s.2),
    fun x r => (requests_input f Y w).zero x r.2⟩

theorem picks_finite (f : C.Finite) (Y : Set Nat) (N : Nat) : (Picks C Y N).Finite := by
  let restrict (t : Picks C Y N) (i : Fin (N+1)) : Sums C N :=
    ⟨t.val i,t.property.2.2.1 i⟩
  let : Fintype (Sums C N) := (sums_finite f N).fintype
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective restrict ?_
  intro u v a
  apply Subtype.ext
  funext i
  by_cases h : i≤N
  · exact congrArg Subtype.val (congrFun a ⟨i,by omega⟩)
  exact (u.property.2.2.2.1 i (by omega)).trans (v.property.2.2.2.1 i (by omega)).symm

theorem Gen.transport (s : Gen U e D h x) (inc : ∀ i, i≤h → U i ⊆ V i) : Gen V e D h x := by
  induction s with
  | zero => exact .zero
  | given t => exact .given (inc _ le_rfl t)
  | scalar t => exact .scalar t
  | add _ _ a b =>
    exact .add (a fun i l => inc i (by omega)) (b fun i l => inc i (by omega))

theorem shrink_pick (z : 0∈C) (l : Y ⊆ upto N)
    (a : (⋂ q, A q)=C) (r : Nathanson.SumSpectrum A=Y) :
    ∃ w ∈ Picks C Y N, Meets A (Seed C Y w) ∧ Clean C Y (Common A) := by
  classical
  obtain ⟨v,c,t,u⟩ := required a r
  let w h := if Below Y h ∧ 1<h ∧ h∉Y then v h else 0
  have sub (i : Nat) : Seed C Y w i ⊆ Requests C Y v i := by
    rintro x ⟨b,p|⟨i1,s,rfl⟩⟩
    · exact .inl p
    exact .inr ⟨i1,s,ite_eq_left ⟨b,i1,s⟩⟩
  refine ⟨w,⟨c.zero,c.one,?_,?_,?_⟩,fun i _ p => t i (sub i p),u⟩
  · intro h
    unfold w
    split
    next b =>
      obtain ⟨⟨k,g,hk⟩,p,d⟩ := b
      have v1 := t h (show v h ∈ Requests C Y v h from .inr ⟨p,d,rfl⟩)
      have t0 : ∀ q, 0 ∈ A q := Set.mem_iInter.mp (a.symm ▸ z)
      exact pad_zero z (u k g (fun q => pad_zero (t0 q) (v1 q) hk)) (l g)
    next => exact pad_zero z (sums_zero _) (Nat.zero_le _)
  · intro h hn
    refine ite_eq_right ?_
    rintro ⟨⟨k,t,p⟩,_⟩
    exact Nat.not_lt_of_ge (p.trans (l t)) hn
  · intro h b i j
    rw [show w h=v h from ite_eq_left ⟨b,i,j⟩]
    exact c.outside h i j

theorem extend_pick [Infinite G] (m : Modulus G e) (z : 0 ∈ C) (f : C.Finite)
    (p : w ∈ Picks C Y N) :
    ∃ v, Choice C Y v ∧ (∀ D, Fits e (Seed C Y w) D → Fits e (Requests C Y v) D) ∧
      ∀ D h, h ∈ Y → Rows e (Requests C Y v) D h ⊆ Rows e (Seed C Y w) D h := by
  classical
  let b h := (kernel_spare m f h).choose
  let v h := if Below Y h then w h else b h
  have sub (i : Nat) (l : Below Y i) : Requests C Y v i ⊆ Seed C Y w i := by
    rintro _ (t|⟨q,t,rfl⟩)
    · exact ⟨l,.inl t⟩
    exact ⟨l,.inr ⟨q,t,ite_eq_left l⟩⟩
  refine ⟨v,⟨p.1,p.2.1,?_⟩,?_,?_⟩
  · intro i g a
    unfold v
    split
    next u => exact p.2.2.2.2 i u g a
    next => exact (kernel_spare m f i).choose_spec.2
  · intro D d
    have low : Below Y 1 := ⟨1,p.2.1,le_rfl⟩
    have o := sum_one.mp (d.2 1 0 ⟨low,.inl ⟨rfl,z⟩⟩)
    rw [nsmul_zero] at o
    refine ⟨d.1,?_⟩
    intro i x l
    by_cases a : Below Y i
    · exact d.2 i x (sub i a l)
    rcases l with ⟨rfl,_⟩|⟨_,_,rfl⟩
    · exact False.elim (a low)
    rw [show v i=b i from ite_eq_right a,show e • b i = 0 from (kernel_spare m f i).choose_spec.1]
    exact pad_zero o (sums_zero _) (Nat.zero_le _)
  · intro D h g x r
    exact Gen.transport r fun i l => sub i ⟨h,g,l⟩

theorem finite_two [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e)
    (f : C.Finite) (z : 0 ∈ C) (l : Y ⊆ upto N) :
    Y ∈ Nathanson.SumH Q C ↔ IndexTest C e N Y := by
  constructor
  · rintro ⟨A,_,a,r⟩
    obtain ⟨w,p,t,g⟩ := shrink_pick z l a r
    exact ⟨w,p,fun h u _ s => g h u (forced_lower e t h s)⟩
  · rintro ⟨w,p,g⟩
    obtain ⟨v,s,d,b⟩ := extend_pick m z f p
    exact (problem_two Q m f Y).mpr ⟨v,s,fun h u _ t =>
      g h u fun D a => b D h u (t _ (d D a))⟩

theorem finite_six [Infinite G] (m : Modulus G e)
    (f : C.Finite) (z : 0 ∈ C) (l : Y ⊆ upto N) :
    Y ∈ Nathanson.SumHstar C ↔ ChainTest C e N Y := by
  constructor
  · rintro ⟨L,c,a,r⟩
    obtain ⟨w,p,t,g⟩ := shrink_pick z l a r
    have lc := (Nathanson.chain_iff L).mp c
    have dec := (ProductIntersections.original_chain.mp lc).1
    obtain ⟨D,d,F,b⟩ := chain_lower m t (fun i j l _ u => dec i j l _ u) lc.1
    exact ⟨w,p,D,d,F,fun h u _ s => g h u (b h s)⟩
  · rintro ⟨w,p,D,i,a,g⟩
    obtain ⟨v,s,d,b⟩ := extend_pick m z f p
    exact (problem_six m f Y).mpr ⟨v,s,D,i,d _ a,fun h u _ t => g h u (b D h u t)⟩

theorem clip {H K P : Set (Set Nat)} (n : 1 ≤ N)
    (u : ∀ Z, Z ∈ H ↔ 0 ∉ Z ∧ 1 ∈ Z ∧ InitialTail (fun h => h ∈ Z) N ∧ Z ∩ upto N ∈ P)
    (v : ∀ Z, Z ∈ K ↔ 0 ∉ Z ∧ 1 ∈ Z ∧ InitialTail (fun h => h ∈ Z) N ∧ Z ∩ upto N ∈ P)
    (X : Set Nat) :
    X ∈ H ↔ InitialTail (fun h => h ∈ X) N ∧ X ∩ upto N ∈ K := by
  rw [u,v,Set.inter_assoc,Set.inter_self]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨c,fun t => a t.1,⟨b,n⟩,?_,d⟩
    exact fun i j g l q => ⟨c i j g l q.1,l.trans q.2⟩
  · rintro ⟨c,a,b,_,d⟩
    exact ⟨fun p => a ⟨p,Nat.zero_le _⟩,b.1,c,d⟩

theorem unchanged (C : Set G) : Shift C (-0) = C := by ext x; simp [Shift]

theorem prefix_two [Infinite G] (Q : Type v) [Infinite Q]
    (f : C.Finite) {a : G} (z : a ∈ C) (m : Modulus G e)
    (cut : Cutoff (Shift C (-a)) e N)
    (sat : 0<e → Indexed.Saturated (Shift C (-a)) e N) (X : Set Nat) :
    X ∈ Nathanson.SumH Q C ↔ InitialTail (fun h => h∈X) N ∧
      IndexTest (Shift C (-a)) e N (X ∩ upto N) := by
  let B := Shift C (-a)
  have d : B.Finite := shift_finite f _
  have n : 0 ∈ B := center z
  obtain ⟨b,g,t⟩ := kernel_spare m d N
  rw [←finite_two Q m d n (Y:=X ∩ upto N) Set.inter_subset_right]
  refine clip (P:=Indexed.Allowed B e N b) (by have := cut.large; omega) ?_ ?_ X
  · intro Y
    rw [Nathanson.sums_two]
    exact Indexed.full_iff f z m cut sat g t (Nathanson.infinite_iff.mpr inferInstance) Y
  · intro Y
    rw [Nathanson.sums_two]
    have s := Indexed.full_iff d n m (by rw [unchanged]; exact cut)
      (by rw [unchanged]; exact sat) g (by rw [unchanged]; exact t)
      (Nathanson.infinite_iff.mpr (inferInstance : Infinite Q)) Y
    rw [unchanged] at s
    exact s

theorem prefix_six [Infinite G]
    (f : C.Finite) {a : G} (z : a ∈ C) (m : Modulus G e)
    (cut : Cutoff (Shift C (-a)) e N) (X : Set Nat) :
    X ∈ Nathanson.SumHstar C ↔ InitialTail (fun h => h∈X) N ∧
      ChainTest (Shift C (-a)) e N (X ∩ upto N) := by
  let B := Shift C (-a)
  have d : B.Finite := shift_finite f _
  have n : 0 ∈ B := center z
  obtain ⟨b,g,t⟩ := kernel_spare m d N
  rw [←finite_six m d n (Y:=X ∩ upto N) Set.inter_subset_right]
  refine clip (P:=Patterns B e N b) (by have := cut.large; omega) ?_ ?_ X
  · intro Y
    rw [Nathanson.sums_six,pattern_iff cut n b Y]
    exact prescribed_iff f z m cut g t
  · intro Y
    rw [Nathanson.sums_six,pattern_iff cut n b Y]
    have s := prescribed_iff (X:=fun h => h∈Y) d n m (N:=N)
      (by rw [unchanged]; exact cut) g (by rw [unchanged]; exact t)
    rw [unchanged] at s
    exact s

#print axioms picks_finite
#print axioms finite_two
#print axioms finite_six
#print axioms prefix_two
#print axioms prefix_six
end AbelianSpectra.Scalar
