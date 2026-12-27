import SharpHorizon
import Mathlib.Data.Fintype.Pi

/-!
# Finite recovery candidates from a commutative normal form

Given a normal form preserving length and value that favors the zero
letter, only finitely many possible multiplicity vectors need to be
examined for holes. The theorem checks the reduction to that finite set.
It is independent of the completion algorithm used to obtain normal forms.
-/

set_option autoImplicit false
namespace AbelianSpectra.Toric
open Single
universe u v
variable {G : Type u} [AddCommGroup G] {I : Type v} [Fintype I]

abbrev Word (I : Type v) := I → Nat

def height (w : Word I) : Nat := ∑ i, w i

def value (a : I → G) (w : Word I) : G := ∑ i, w i • a i

variable [DecidableEq I] {a : I → G} {o i : I} {w v : Word I}
  {x : G} {h N : Nat} {F : Set (Word I)} {nf : Word I → Word I}

def bump (w : Word I) (i : I) : Word I := fun j => w j + if j=i then 1 else 0

theorem height_bump (w : Word I) (i : I) : height (bump w i) = height w + 1 := by
  simp [height,bump,Finset.sum_add_distrib]

theorem value_bump (a : I → G) (w : Word I) (i : I) :
    value a (bump w i) = value a w + a i := by
  have h (j : I) : (if j=i then 1 else 0 : Nat) • a j = if j=i then a j else 0 := by
    split <;> simp
  simp only [value,bump,add_nsmul,Finset.sum_add_distrib,h]
  simp

omit [Fintype I] in
theorem unbump (p : 0<w i) : ∃ v, w=bump v i := by
  refine ⟨fun j => if j=i then w j-1 else w j,?_⟩
  funext j
  by_cases e : j=i
  · subst j
    simp [bump,Nat.sub_add_cancel p]
  simp [bump,e]

theorem word_of_sum (s : x∈Sums (Set.range a) h) : ∃ w, height w=h ∧ value a w=x := by
  induction h generalizing x with
  | zero =>
    refine ⟨fun _ => 0,by simp [height],?_⟩
    simp [value,sum_zero.mp s]
  | succ h ih =>
    obtain ⟨_,⟨i,rfl⟩,y,t,rfl⟩ := sum_succ.mp s
    obtain ⟨w,k,u⟩ := ih t
    exact ⟨bump w i,by rw [height_bump,k],by rw [value_bump,u,add_comm]⟩

theorem sum_of_word (p : height w=h) : value a w∈Sums (Set.range a) h := by
  induction h generalizing w with
  | zero =>
    have z : ∀ i, w i=0 := by
      intro i
      have r : w i≤height w := Finset.single_le_sum (f:=w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    apply sum_zero.mpr
    simp [value,z]
  | succ h ih =>
    have b : ∃ i, 0<w i := by
      by_contra t
      have z : ∀ i, w i=0 := fun i => Nat.eq_zero_of_not_pos (fun k => t ⟨i,k⟩)
      simp [height,z] at p
    obtain ⟨i,r⟩ := b
    obtain ⟨v,rfl⟩ := unbump r
    rw [height_bump] at p
    rw [value_bump,add_comm (value a v)]
    exact (sum_succ (C:=Set.range a) (h:=h)).mpr ⟨_,⟨i,rfl⟩,_,ih (w:=v) (by omega),rfl⟩

theorem strip (z : a o=0) (p : height w=h+1) (r : 0<w o) :
    value a w ∈ Sums (Set.range a) h := by
  obtain ⟨v,rfl⟩ := unbump r
  rw [height_bump] at p
  rw [value_bump,z,add_zero]
  exact sum_of_word (by omega)

def Standard (F : Set (Word I)) (w : Word I) := ∀ L∈F, ¬∀ i, L i≤w i

structure Canonical (a : I → G) (o : I) (F : Set (Word I))
    (nf : Word I → Word I) : Prop where
  origin : a o=0
  length : ∀ w, height (nf w)=height w
  evaluate : ∀ w, value a (nf w)=value a w
  normal : ∀ w, Standard F (nf w)
  fixed : ∀ w, Standard F w → nf w=w
  unique : ∀ w v, height w=height v → value a w=value a v → nf w=nf v
  favor : ∀ w, w o≤nf w o

/-- Every nonzero letter in the alphabet contributes a possible exponent:
one less than the corresponding exponent of some forbidden divisor. -/
def Corners (o : I) (F : Set (Word I)) : Set (Word I) :=
  {b | b o=0 ∧ Standard F b ∧ ∀ i, i≠o → ∃ L∈F, L o=0 ∧ L i=b i+1}

theorem corners_finite (o : I) (f : F.Finite) : (Corners o F).Finite := by
  let opts (i : I) : Finset Nat := insert 0 (f.toFinset.image (fun L => L i-1))
  apply (Fintype.piFinset opts).finite_toSet.subset
  intro b h
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases e : i=o
  · subst i
    exact Finset.mem_insert.mpr (.inl h.1)
  obtain ⟨L,p,_,t⟩ := h.2.2 i e
  exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨L,f.mem_toFinset.mpr p,by simp [t]⟩))

omit [Fintype I] in
theorem at_limit (g : Standard F w) (z : w o=0) (t : i≠o)
    (p : ¬ Standard F (bump w i)) : ∃ L∈F, L o=0 ∧ L i=w i+1 := by
  unfold Standard at p
  push Not at p
  obtain ⟨L,s,d⟩ := p
  have a := d o
  simp [bump,t.symm,z] at a
  have b := d i
  simp [bump] at b
  refine ⟨L,s,a,?_⟩
  by_contra u
  apply g L s
  intro j
  by_cases e : j=i
  · subst j
    omega
  simpa [bump,e] using d j

theorem Canonical.zero_letter (c : Canonical a o F nf) (p : height w=h+1) :
    0<nf w o ↔ value a w ∈ Sums (Set.range a) h := by
  constructor
  · intro b
    rw [←c.evaluate w]
    exact strip c.origin ((c.length _).trans p) b
  intro t
  obtain ⟨v,l,u⟩ := word_of_sum t
  have r : nf w=nf (bump v o) := c.unique _ _ (by rw [p,height_bump,l])
    (by rw [value_bump,u,c.origin,add_zero])
  rw [r]
  exact lt_of_lt_of_le (by simp [bump]) (c.favor _)

theorem Canonical.corners (c : Canonical a o F nf) (p : height w=h+1)
    (g : Hole (Set.range a) h (value a w)) : nf w∈Corners o F := by
  have z := Nat.eq_zero_of_not_pos (fun r => g.gap ((c.zero_letter p).mp r))
  refine ⟨z,c.normal _,?_⟩
  intro i t
  apply at_limit (c.normal _) z t
  intro d
  have u : 0<nf (bump (nf w) i) o := by
    apply (c.zero_letter (h:=h+1) (by rw [height_bump,c.length,p])).mpr
    rw [value_bump,c.evaluate]
    exact g.absorb _ ⟨i,rfl⟩
  rw [c.fixed _ d] at u
  simp [bump,t.symm,z] at u

def Tested (o : I) (F : Set (Word I)) (nf : Word I → Word I) : Set (Word I) :=
  {b∈Corners o F | 3≤height b ∧ ∀ i, 0<nf (bump b i) o}

theorem tested_finite (o : I) (f : F.Finite) (nf : Word I → Word I) :
    (Tested o F nf).Finite := (corners_finite o f).subset (fun _ b => b.1)

theorem Canonical.holes (c : Canonical a o F nf) (l : 2≤h) :
    Hole (Set.range a) h x ↔
      ∃ b∈Tested o F nf, height b=h+1 ∧ value a b=x := by
  constructor
  · intro g
    obtain ⟨w,p,rfl⟩ := word_of_sum (g.high ⟨o,c.origin⟩)
    have t := (c.length w).trans p
    refine ⟨nf w,⟨c.corners p g,by omega,?_⟩,t,c.evaluate w⟩
    intro i
    apply (c.zero_letter (h:=h+1) (by rw [height_bump,t])).mpr
    rw [value_bump,c.evaluate]
    exact g.absorb _ ⟨i,rfl⟩
  rintro ⟨b,⟨v,_,s⟩,q,rfl⟩
  constructor
  · intro g
    have t := (c.zero_letter q).mpr g
    rw [c.fixed _ v.2.1,v.1] at t
    exact Nat.lt_irrefl 0 t
  rintro _ ⟨i,rfl⟩
  rw [←value_bump]
  exact (c.zero_letter (h:=h+1) (by rw [height_bump,q])).mp (s i)

theorem Canonical.cutoff (c : Canonical a o F nf) (l : 2≤N) :
    Cutoff (Set.range a) 0 N ↔ ∀ b∈Tested o F nf, height b≤N := by
  rw [cutoff_iff l]
  constructor
  · intro p b r
    by_contra u
    exact p (height b-1) (by omega) ⟨value a b,(c.holes (by omega)).mpr ⟨b,r,by omega,rfl⟩⟩
  rintro p i t ⟨x,u⟩
  obtain ⟨b,r,j,_⟩ := (c.holes (l.trans t)).mp u
  have := p b r
  omega

#print axioms corners_finite
#print axioms tested_finite
#print axioms Canonical.holes
#print axioms Canonical.cutoff
end AbelianSpectra.Toric
