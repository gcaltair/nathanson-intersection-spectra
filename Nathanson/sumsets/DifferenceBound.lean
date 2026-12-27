import SharpHorizon

/-!
# From a bound for short zero sums to a bound for the last hole

The comparison happens word by word. In each presentation of a hole at
order h as h+1 letters every letter occurs fewer than B times. Here B is
any bound for short zero sums in the fixed difference alphabet C-C.
-/
set_option autoImplicit false
namespace AbelianSpectra.Difference
open Single
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G}
  {x y : G} {h B : Nat}
  {L R U V : List G}

def Alphabet (C : Set G) := {t | ∃ a∈C, ∃ b∈C, a-b=t}

def Short (C : Set G) (B : Nat) := ∀ L : List G, L≠[] → L.sum=0 →
  (∀ a∈L, a∈Alphabet C) →
  ∃ P Q : List G, L.Perm (P++Q) ∧ P≠[] ∧ P.length≤B ∧ P.sum=0

omit [AddCommGroup G] in
theorem remove_head (g : (x::L).Perm (U++V)) (p : x∈U) :
    ∃ U', L.Perm (U'++V) ∧ U.Perm (x::U') := by
  classical
  have a := List.perm_cons_erase p
  exact ⟨_,(g.trans (a.append (List.Perm.refl V))).cons_inv,a⟩

theorem Short.compress (s : Short C B) (p : -x∈Alphabet C)
    (t : ∀ a∈L, a∈Alphabet C) (q : L.sum=x) :
    ∃ P Q : List G, L.Perm (P++Q) ∧ P.length<B ∧ P.sum=x := by
  generalize eq : L.length=n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    have a : ∀ c∈(-x::L), c∈Alphabet C := List.forall_mem_cons.mpr ⟨p,t⟩
    obtain ⟨U,V,g,n,l,b⟩ := s (-x::L) (by simp) (by rw [List.sum_cons,q,neg_add_cancel]) a
    rcases List.mem_append.mp (g.subset List.mem_cons_self) with m|m
    · obtain ⟨U',r,j⟩ := remove_head g m
      have eq := j.length_eq
      rw [List.length_cons] at eq
      rw [j.sum_eq,List.sum_cons,neg_add_eq_zero] at b
      exact ⟨_,_,r,by omega,b.symm⟩
    obtain ⟨V',r,j⟩ := remove_head (g.trans List.perm_append_comm) m
    have lt : V'.length<L.length := by
      have z := r.length_eq
      rw [List.length_append] at z
      have := List.length_pos_iff.mpr n
      omega
    have w : V'.sum=x := by rwa [r.sum_eq,List.sum_append,b,add_zero] at q
    obtain ⟨P,Q,v,k,o⟩ := ih _ (lt.trans_eq eq) (L:=V') (fun _ m => t _ (r.symm.subset (List.mem_append_left _ m))) w rfl
    exact ⟨P,Q++U,r.trans (by rw [←List.append_assoc]; exact v.append (List.Perm.refl U)),k,o⟩

omit [AddCommGroup G] in
theorem split_map {α : Type v} (f : α → G) {P : List α}
    (p : (P.map f).Perm (L++R)) :
    ∃ U V : List α, P.Perm (U++V) ∧ U.map f=L ∧ V.map f=R := by
  have u : Relation.Comp (· = List.map f ·) List.Perm (L++R) P := by
    rw [List.eq_map_comp_perm]
    exact p.symm
  obtain ⟨T,g,t⟩ := u
  obtain ⟨U,V,rfl,h,k⟩ := List.map_eq_append_iff.mp g.symm
  exact ⟨U,V,t.symm,h,k⟩

def diff (z : G × G) := z.1-z.2

theorem difference (P : List (G × G)) :
    (P.map diff).sum=(P.map Prod.fst).sum-(P.map Prod.snd).sum := by
  induction P with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,ih,diff]
    abel

theorem Short.change (s : Short C B) (z : 0∈C) (c : y∈C)
    (a : ∀ x∈L, x∈C) (b : ∀ x∈R, x∈C)
    (l : L.length=R.length) (r : R.sum=L.sum+y) :
    ∃ U V W : List G, L.Perm (U++V) ∧ U.length<B ∧ W.length=U.length ∧
      (∀ x∈W, x∈C) ∧ W.sum=U.sum+y := by
  let T := R.zip L
  have f : T.map Prod.fst=R := List.map_fst_zip l.ge
  have g : T.map Prod.snd=L := List.map_snd_zip l.le
  have u : ∀ v∈T.map diff, v∈Alphabet C := by
    rintro _ p
    obtain ⟨⟨i,j⟩,t,rfl⟩ := List.mem_map.mp p
    obtain ⟨q,w⟩ := List.of_mem_zip t
    exact ⟨i,b i q,j,a j w,rfl⟩
  have j : (T.map diff).sum=y := by rw [difference,f,g,r,add_sub_cancel_left]
  obtain ⟨P,Q,k,m,p⟩ := s.compress ⟨0,z,y,c,zero_sub y⟩ u j
  obtain ⟨A,D,e,rfl,rfl⟩ := split_map diff k
  have l' := e.map Prod.snd
  rw [g,List.map_append] at l'
  rw [difference] at p
  rw [List.length_map] at m
  refine ⟨_,_,A.map Prod.fst,l',by simpa,by simp,?_,?_⟩
  · intro x t
    apply b x
    rw [←f]
    apply (e.symm.map Prod.fst).subset
    rw [List.map_append]
    exact List.mem_append_left _ t
  rw [sub_eq_iff_eq_add.mp p,add_comm]

#print axioms Short.change
end AbelianSpectra.Difference
