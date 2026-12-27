import ScalarPrefix

/-!
# Truncating the set of successes

For a fixed finite nonempty core in an infinite abelian group, any
realizable spectrum may be shortened at any positive position. The
larger tested successes supply a finite reservoir of witnesses.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v} {C : Set G}
    {A : Q → Set G} {X Y : Set Nat} {e N : Nat}

theorem take_prefix (z : 0∈C) (n : 1≤N) (a : (⋂ q, A q)=C) (r : SumSpectrum A=X) :
    ∃ w ∈ Picks C (X ∩ upto N) N, Meets A (Seed C (X ∩ upto N) w) ∧
      Clean C (X ∩ upto N) (Common A) := by
  classical
  obtain ⟨v,c,t,u⟩ := required a r
  let Y := X ∩ upto N
  have low {i : Nat} (b : Below Y i) : i≤N := by
    obtain ⟨k,g,l⟩ := b
    exact l.trans g.2
  let w h := if Below Y h ∧ 1<h ∧ h∉Y then v h else 0
  have sub (i : Nat) : Seed C Y w i ⊆ Requests C X v i := by
    rintro x ⟨b,p|⟨i1,s,rfl⟩⟩
    · exact .inl p
    exact .inr ⟨i1,fun e => s ⟨e,low b⟩,ite_eq_left ⟨b,i1,s⟩⟩
  refine ⟨w,⟨fun h => c.zero h.1,⟨c.one,n⟩,?_,?_,?_⟩,
    fun i _ p => t i (sub i p),fun i p => u i p.1⟩
  · intro h
    unfold w
    split
    next b =>
      obtain ⟨⟨k,g,hk⟩,p,d⟩ := b
      have v1 := t h (show v h ∈ Requests C X v h from
        .inr ⟨p,fun e => d ⟨e,hk.trans g.2⟩,rfl⟩)
      have t0 : ∀ q, 0 ∈ A q := Set.mem_iInter.mp (a.symm ▸ z)
      exact pad_zero z (u k g.1 (fun q => pad_zero (t0 q) (v1 q) hk)) g.2
    next => exact pad_zero z (sums_zero _) (Nat.zero_le _)
  · intro h hn
    exact ite_eq_right (fun p => Nat.not_lt_of_ge (low p.1) hn)
  · intro h b i j
    rw [show w h=v h from ite_eq_left ⟨b,i,j⟩]
    exact c.outside h i (fun x => j ⟨x,low b⟩)

theorem necessary_two (e : Nat) (z : 0∈C) (n : 1≤N)
    (p : X∈SumH Q C) : IndexTest C e N (X ∩ upto N) := by
  obtain ⟨A,_,c,x⟩ := p
  obtain ⟨w,t,h,u⟩ := take_prefix z n c x
  exact ⟨w,t,fun i g _ s => u i g (forced_lower e h i s)⟩

theorem necessary_six (m : Modulus G e) (z : 0∈C) (n : 1≤N)
    (p : X∈SumHstar C) : ChainTest C e N (X ∩ upto N) := by
  obtain ⟨L,c,a,r⟩ := p
  obtain ⟨w,t,h,u⟩ := take_prefix z n a r
  have lc := (Nathanson.chain_iff L).mp c
  have dec := (ProductIntersections.original_chain.mp lc).1
  obtain ⟨D,d,F,b⟩ := chain_lower m h (fun i j l _ s => dec i j l _ s) lc.1
  exact ⟨w,t,D,d,F,fun i g _ s => u i g (b i s)⟩

theorem truncate_two [Infinite G] [Infinite Q] (f : C.Finite) (z : 0∈C) (n : 1≤N)
    (p : X∈SumH Q C) : X ∩ upto N∈SumH Q C := by
  obtain ⟨e,m⟩ := modulus_exists G
  exact (finite_two Q m f z Set.inter_subset_right).mpr (necessary_two e z n p)

theorem truncate_six [Infinite G] (f : C.Finite) (z : 0∈C) (n : 1≤N)
    (p : X∈SumHstar C) : X ∩ upto N∈SumHstar C := by
  obtain ⟨_,m⟩ := modulus_exists G
  exact (finite_six m f z Set.inter_subset_right).mpr (necessary_six m z n p)

theorem widen_two [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e)
    (f : C.Finite) (z : 0∈C) (d : IndexTest C e N Y) : Y ∈ SumH Q C := by
  obtain ⟨w,p,g⟩ := d
  obtain ⟨v,s,b,u⟩ := extend_pick m z f p
  exact (problem_two Q m f Y).mpr ⟨v,s,fun h t _ r => g h t fun D a =>
    u D h t (r _ (b D a))⟩

theorem widen_six [Infinite G] (m : Modulus G e) (f : C.Finite) (z : 0∈C)
    (t : ChainTest C e N Y) : Y ∈ SumHstar C := by
  obtain ⟨w,p,D,i,a,g⟩ := t
  obtain ⟨v,s,b,u⟩ := extend_pick m z f p
  exact (problem_six m f Y).mpr ⟨v,s,D,i,b _ a,fun h l _ r => g h l (u D h l r)⟩

#print axioms truncate_two
#print axioms truncate_six
#print axioms widen_two
#print axioms widen_six
end AbelianSpectra.Scalar
