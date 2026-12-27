import DifferenceBound

/-!
# Multiplicity bounds for every representation of a hole
-/
set_option autoImplicit false
namespace AbelianSpectra.Difference
open Single
universe u
variable {G : Type u} [AddCommGroup G] {C : Set G}
  {x y : G} {h B : Nat} {L : List G}

theorem cancel (n : L.length=h+1) (a : ∀ z∈L, z∈C)
    (r : L.sum=x+y) (p : y∈L) : x∈Sums C h := by
  classical
  have q := List.perm_cons_erase p
  refine ⟨_,?_,fun _ b => a _ (q.symm.subset (List.mem_cons_of_mem y b)),?_⟩
  · have t := q.length_eq
    rw [List.length_cons] at t
    omega
  rw [q.sum_eq,List.sum_cons,add_comm x y] at r
  exact add_left_cancel r

theorem count_bound [DecidableEq G] (s : Short C B) (z : 0∈C)
    (g : Hole C h x) (c : y∈C) (n : L.length=h+1) (a : ∀ z∈L, z∈C)
    (r : L.sum=x) : L.count y < B := by
  obtain ⟨R,l,b,t⟩ := g.absorb y c
  obtain ⟨U,V,W,p,u,w,i,o⟩ := s.change z c a b (n.trans l.symm) (by rw [r,t])
  have q : y∉V := by
    intro v
    apply g.gap
    have e := p.length_eq
    rw [List.length_append] at e
    apply cancel (L:=W++V) (y:=y) (by rw [List.length_append]; omega) _ _
      (List.mem_append_right _ v)
    · exact List.forall_mem_append.mpr ⟨i,fun _ k => a _ (p.symm.subset (List.mem_append_right _ k))⟩
    rw [List.sum_append,o,add_right_comm,←List.sum_append,←p.sum_eq,r]
  rw [p.count_eq,List.count_append,List.count_eq_zero.mpr q,Nat.add_zero]
  exact List.count_le_length.trans_lt u

theorem Short.cap (s : Short C B) (z : 0∈C) (f : C.Finite)
    (g : Hole C h x) : h+1≤(f.toFinset.card-1)*(B-1) := by
  classical
  obtain ⟨L,n,a,r⟩ := g.high z
  have no : 0∉L := by
    intro t
    exact g.gap (cancel n a (by rw [add_zero]; exact r) t)
  have w := List.sum_le_length_nsmul (L.dedup.map fun v => L.count v) (B-1) (by
    intro k t
    obtain ⟨c,b,rfl⟩ := List.mem_map.mp t
    have j := count_bound s z g (a c (List.mem_dedup.mp b)) n a r
    omega)
  rw [List.sum_map_count_dedup_eq_length,List.length_map,n,smul_eq_mul] at w
  apply w.trans
  apply Nat.mul_le_mul_right
  rw [←List.toFinset_card_of_nodup (List.nodup_dedup _),
    ←Finset.card_erase_of_mem (f.mem_toFinset.mpr z)]
  apply Finset.card_le_card
  intro v t
  have b := List.mem_dedup.mp (List.mem_toFinset.mp t)
  exact Finset.mem_erase.mpr ⟨fun e => no (e ▸ b),f.mem_toFinset.mpr (a _ b)⟩

theorem Short.cutoff (s : Short C B) (z : 0∈C) (f : C.Finite) :
    Cutoff C 0 (max 2 ((f.toFinset.card-1)*(B-1))) := by
  apply (cutoff_iff (le_max_left _ _)).mpr
  rintro h n ⟨x,g⟩
  have := s.cap z f g
  omega

#print axioms count_bound
#print axioms Short.cap
#print axioms Short.cutoff
end AbelianSpectra.Difference
