import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card

/-!
# An explicit short zero-sum bound with a finite factor

At each integer coordinate reorder the letters by the sign of the running
sum. The partial sums stay in an interval of length twice the coordinate
bound. Split the word into short blocks of zero sum in this coordinate,
and apply the induction hypothesis to the list of blocks. The last
coordinate, in any finite abelian group, uses ordinary prefix collisions.

The intermediate theorem works with arbitrary letters and values, so
equal values do not cause any loss of the original letters.
-/

set_option autoImplicit false
namespace AbelianSpectra.SmallZero
universe u v w
variable {A : Type u} {G : Type v} [AddCommGroup G]
  {K : Type w} [AddCommGroup K] [Fintype K]
  {r M n : Nat} {L : List A}

def bound : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | r+1, M, k => (2*M+1) * bound r ((2*M+1)*M) k

def total (f : A → G) (L : List A) : G := (L.map f).sum

theorem total_nil (f : A → G) : total f [] = 0 := rfl

theorem total_cons (f : A → G) (x : A) (L : List A) :
    total f (x::L) = f x + total f L := by
  simp only [total,List.map_cons,List.sum_cons]

theorem total_append (f : A → G) (U V : List A) :
    total f (U++V) = total f U + total f V := by
  simp only [total,List.map_append,List.sum_append]

theorem total_flatten (f : A → G) (D : List (List A)) :
    total f D.flatten = total (total f) D := by
  simp only [total,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  rfl

theorem total_perm (f : A → G) {U V : List A} (e : U.Perm V) :
    total f U = total f V := (e.map f).sum_eq

theorem total_zero (f : A → G) (b : ∀ x∈L, f x=0) : total f L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [total_cons,b a (.head _),ih (fun x t => b x (.tail _ t)),zero_add]

theorem total_abs (f : A → Int) (b : ∀ x∈L, (f x).natAbs≤M) :
    (total f L).natAbs ≤ L.length * M := by
  induction L with
  | nil => simp [total_nil]
  | cons a L ih =>
    rw [List.length_cons,Nat.succ_mul,total_cons]
    have t := Int.natAbs_add_le (f a) (total f L)
    have g := b a (.head _)
    have k := ih (fun x t => b x (.tail _ t))
    omega

theorem low_letter (f : A → Int) (u : L≠[]) (e : total f L ≤ 0) :
    ∃ x∈L, f x ≤ 0 := by
  induction L with
  | nil => exact (u rfl).elim
  | cons x L ih =>
    rw [total_cons] at e
    by_cases h : f x≤0
    · exact ⟨x,.head _,h⟩
    have b : L≠[] := by
      rintro rfl
      rw [total_nil] at e
      omega
    obtain ⟨y,t,a⟩ := ih b (by omega)
    exact ⟨y,.tail _ t,a⟩

theorem high_letter (f : A → Int) (u : L≠[]) (e : 0 ≤ total f L) :
    ∃ x∈L, 0 ≤ f x := by
  induction L with
  | nil => exact (u rfl).elim
  | cons x L ih =>
    rw [total_cons] at e
    by_cases h : 0≤f x
    · exact ⟨x,.head _,h⟩
    have b : L≠[] := by
      rintro rfl
      rw [total_nil] at e
      omega
    obtain ⟨y,t,a⟩ := ih b (by omega)
    exact ⟨y,.tail _ t,a⟩

theorem balance (f : A → Int) (b : ∀ x∈L, (f x).natAbs≤M)
    {t : Int} (u : t.natAbs≤M) (z : t+total f L=0) :
    ∃ R : List A, L.Perm R ∧ ∀ i, (t+total f (R.take i)).natAbs≤M := by
  classical
  generalize k : L.length = n
  induction n using Nat.strong_induction_on generalizing L t with
  | ind n ih =>
    by_cases ne : L=[]
    · subst L
      exact ⟨[],.rfl,fun i => by simpa only [List.take_nil,total_nil,add_zero] using u⟩
    have a : ∃ x∈L, (t+f x).natAbs≤M := by
      rcases le_total t 0 with h|h
      · obtain ⟨x,l,p⟩ := high_letter f ne (by omega)
        have := b x l
        exact ⟨x,l,by omega⟩
      obtain ⟨x,l,p⟩ := low_letter f ne (by omega)
      have := b x l
      exact ⟨x,l,by omega⟩
    obtain ⟨x,l,p⟩ := a
    let V := L.erase x
    have w : L.Perm (x :: V) := List.perm_cons_erase l
    have j := w.length_eq
    rw [List.length_cons] at j
    have g : ∀ y∈V, (f y).natAbs≤M :=
      fun y e => b y (w.mem_iff.mpr (.tail _ e))
    rw [total_perm f w,total_cons,←add_assoc] at z
    obtain ⟨R,m,v⟩ := ih V.length (by omega) g p z rfl
    refine ⟨x::R,w.trans (m.cons x),?_⟩
    rintro (_|i)
    · simpa only [List.take_zero,total_nil,add_zero] using u
    rw [List.take_succ_cons,total_cons,←add_assoc]
    exact v i

theorem short_of_keys {F : Type w} [Fintype F] (f : A → G)
    (u : L≠[]) (z : total f L=0) (h : Fintype.card F≤n)
    (key : Nat → F) (read : ∀ i j, key i=key j →
      total f (L.take i)=total f (L.take j)) :
    ∃ P Q : List A, L.Perm (P++Q) ∧ P≠[] ∧ P.length≤n ∧ total f P=0 := by
  by_cases b : L.length≤n
  · exact ⟨L,[],by rw [List.append_nil],u,b,z⟩
  have pair : ∃ i j : Nat, i<j ∧ j≤n ∧ key i=key j := by
    by_contra none
    have inj : Function.Injective (fun i : Fin (n+1) => key i.val) := by
      intro a b t
      rcases lt_trichotomy a.val b.val with l|l|l
      · exact (none ⟨_,_,l,by omega,t⟩).elim
      · exact Fin.ext l
      exact (none ⟨_,_,l,by omega,t.symm⟩).elim
    have a := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at a
    omega
  obtain ⟨i,j,l,s,t⟩ := pair
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
  let P := (L.drop i).take k
  have len : P.length=k := by
    rw [show P=(L.drop i).take k from rfl,List.length_take,List.length_drop]
    omega
  have e := read _ _ t
  rw [List.take_add,total_append] at e
  have split : L=(L.take i ++ P) ++ L.drop (i+k) := by
    rw [show L.take i ++ P = L.take (i+k) from List.take_add.symm,List.take_append_drop]
  refine ⟨P,L.take i ++ L.drop (i+k),?_,List.length_pos_iff_ne_nil.mp (by omega),by omega,?_⟩
  · rw [←List.append_assoc]
    exact (List.Perm.trans (show L.Perm ((L.take i ++ P) ++ L.drop (i+k)) by
      exact split ▸ List.Perm.rfl) (List.perm_append_comm.append_right _))
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem axis (f : A → Int) (u : L≠[]) (z : total f L=0)
    (b : ∀ x∈L, (f x).natAbs≤M) :
    ∃ P Q : List A, L.Perm (P++Q) ∧ P≠[] ∧ P.length≤2*M+1 ∧ total f P=0 := by
  obtain ⟨R,r,w⟩ := balance f b (t:=0) (by simp) (by simpa only [zero_add] using z)
  simp only [zero_add] at w
  have z' := (total_perm f r).symm.trans z
  have u' : R≠[] := List.length_pos_iff_ne_nil.mp
    (r.length_eq ▸ List.length_pos_iff_ne_nil.mpr u)
  let key (i : Nat) : Fin (2*M+1) :=
    ⟨((M:Int)+total f (R.take i)).toNat,by have := w i; omega⟩
  have read : ∀ i j, key i=key j → total f (R.take i) = total f (R.take j) := by
    intro i j eq
    have a := w i
    have c := w j
    have t := congrArg Fin.val eq
    simp only [key] at t
    omega
  obtain ⟨P,Q,s,g,v,k⟩ := short_of_keys f u' z' (by rw [Fintype.card_fin]) key read
  exact ⟨P,Q,r.trans s,g,v,k⟩

/-- Split all letters, with multiplicity, into short blocks in one axis. -/
theorem blocks (f : A → Int) (z : total f L=0) (b : ∀ x∈L, (f x).natAbs≤M) :
    ∃ D : List (List A), L.Perm D.flatten ∧
      ∀ P∈D, P≠[] ∧ P.length≤2*M+1 ∧ total f P=0 := by
  generalize k : L.length=n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases u : L=[]
    · subst L
      exact ⟨[],.rfl,by simp⟩
    obtain ⟨P,Q,w,t,s,g⟩ := axis f u z b
    have a := w.length_eq
    rw [List.length_append] at a
    have pos := List.length_pos_iff_ne_nil.mpr t
    rw [total_perm f w,total_append,g,zero_add] at z
    have e : ∀ x∈Q, (f x).natAbs≤M :=
      fun x y => b x (w.mem_iff.mpr (List.mem_append.mpr (.inr y)))
    obtain ⟨D,m,h⟩ := ih Q.length (by omega) z e rfl
    refine ⟨P::D,w.trans (m.append_left P),?_⟩
    intro R r
    rcases List.mem_cons.mp r with rfl|v
    · exact ⟨t,s,g⟩
    exact h _ v

theorem flatten_length {D : List (List A)} (s : ∀ P∈D, P.length≤n) :
    D.flatten.length ≤ n*D.length := by
  induction D with
  | nil => simp
  | cons P D ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have a := s P (.head _)
    have b := ih fun x p => s x (.tail _ p)
    omega

/-- Short zero-sum extraction with arbitrary labels and integer coordinates.
The conclusion keeps labels, so it can also be applied to a list of blocks. -/
theorem coordinates (p : Fin r → A → Int) (q : A → K) (L : List A) (ne : L≠[])
    (s : ∀ i, total (p i) L=0) (z : total q L=0)
    (b : ∀ x∈L, ∀ i, (p i x).natAbs≤M) :
    ∃ P Q : List A, L.Perm (P++Q) ∧ P≠[] ∧
      P.length≤bound r M (Fintype.card K) ∧ (∀ i, total (p i) P=0) ∧ total q P=0 := by
  induction r generalizing A M with
  | zero =>
    obtain ⟨P,Q,w,g,l,t⟩ := short_of_keys q ne z le_rfl (fun i => total q (L.take i))
      (fun _ _ e => e)
    exact ⟨P,Q,w,g,l,fun i => Fin.elim0 i,t⟩
  | succ r ih =>
    obtain ⟨D,w,g⟩ := blocks (p 0) (s 0) (fun x t => b x t 0)
    have a : D≠[] := by
      rintro rfl
      have t := w.length_eq
      exact ne (List.eq_nil_of_length_eq_zero t)
    let p' (i : Fin r) := total (p i.succ)
    have s' (i : Fin r) : total (p' i) D=0 := by
      rw [←total_flatten,←total_perm _ w]
      exact s _
    have z' : total (total q) D=0 := by rw [←total_flatten,←total_perm _ w,z]
    have b' (P : List A) (t : P∈D) (i : Fin r) :
        (p' i P).natAbs≤(2*M+1)*M := by
      apply Nat.le_trans _ (Nat.mul_le_mul_right M (g _ t).2.1)
      apply total_abs
      exact fun x h => b x (w.mem_iff.mpr (List.mem_flatten.mpr ⟨P,t,h⟩)) i.succ
    obtain ⟨U,V,rw',un,ul,us,uz⟩ := ih p' (total q) D a s' z' b'
    have h (P : List A) (t : P∈U) := g P (rw'.mem_iff.mpr (List.mem_append.mpr (.inl t)))
    refine ⟨U.flatten,V.flatten,?_,?_,?_,?_,?_⟩
    · rw [←List.flatten_append]
      exact w.trans rw'.flatten
    · intro v
      cases U with
      | nil => exact un rfl
      | cons P _ => exact (h P (.head _)).1 (List.flatten_eq_nil_iff.mp v P (.head _))
    · exact (flatten_length (fun P t => (h P t).2.1)).trans (Nat.mul_le_mul_left _ ul)
    · intro i
      rw [total_flatten]
      refine Fin.cases ?_ (fun j => us j) i
      exact total_zero _ fun P t => (h P t).2.2
    rw [total_flatten]
    exact uz

theorem short (p : Fin r → G →+ Int) (q : G →+ K)
    (inj : ∀ x, (∀ i, p i x=0) → q x=0 → x=0)
    (L : List G) (ne : L≠[]) (z : L.sum=0)
    (b : ∀ x∈L, ∀ i, (p i x).natAbs≤M) :
    ∃ P Q : List G, L.Perm (P++Q) ∧ P≠[] ∧
      P.length≤bound r M (Fintype.card K) ∧ P.sum=0 := by
  have t (i : Fin r) : total (p i) L=0 := by rw [total,←map_list_sum,z,map_zero]
  have s : total q L=0 := by rw [total,←map_list_sum,z,map_zero]
  obtain ⟨P,Q,w,n,l,a,d⟩ := coordinates (fun i => ⇑(p i)) q L ne t s b
  refine ⟨P,Q,w,n,l,inj _ ?_ ?_⟩
  · intro i
    rw [map_list_sum]
    exact a i
  rw [map_list_sum]
  exact d

#print axioms axis
#print axioms coordinates
#print axioms short
end AbelianSpectra.SmallZero
