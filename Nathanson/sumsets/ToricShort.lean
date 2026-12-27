import ToricHole
import DifferenceBound

/-!
# A bounded forbidden-subword certificate without a normal-form assumption

Fix a bound B for short zero sums in C−C. A presentation of length n
can be shortened by one letter exactly when it contains such a shorter
factor of length at most B. Consequently a possibly incomplete list of
shortenable words is a valid global certificate as soon as it detects all
shortenable words of length at most B.
-/
set_option autoImplicit false
namespace AbelianSpectra.Toric
open Single Difference
universe u v
variable {G : Type u} [AddCommGroup G] {I : Type v} [Fintype I] [DecidableEq I]
  {a : I → G} {o i : I} {w v : Word I} {F : Set (Word I)}
  {x : G} {B h N : Nat}

def tally (L : List I) : Word I := fun i => L.count i

omit [Fintype I] in
theorem tally_cons (L : List I) (i : I) : tally (i::L)=bump (tally L) i := by
  funext j
  by_cases p : j=i
  · subst j
    simp [tally,bump]
  simp [tally,bump,p,Ne.symm p]

theorem tally_height (L : List I) : height (tally L)=L.length := by
  induction L with
  | nil => simp [tally,height]
  | cons i L ih => rw [tally_cons,height_bump,ih,List.length_cons]

theorem tally_value (L : List I) (a : I → G) : value a (tally L)=(L.map a).sum := by
  induction L with
  | nil => simp [tally,value]
  | cons i L ih => rw [tally_cons,value_bump,ih,List.map_cons,List.sum_cons,add_comm]

theorem realize_tally (w : Word I) : ∃ L, tally L=w := by
  generalize eq : height w=h
  induction h generalizing w with
  | zero =>
    refine ⟨[],?_⟩
    funext i
    have r : w i≤height w := Finset.single_le_sum (f:=w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp [tally,show w i=0 by omega]
  | succ h ih =>
    have b : ∃ i, 0<w i := by
      by_contra t
      have z : ∀ i, w i=0 := fun i => Nat.eq_zero_of_not_pos (fun k => t ⟨i,k⟩)
      simp [height,z] at eq
    obtain ⟨i,t⟩ := b
    obtain ⟨v,rfl⟩ := unbump t
    rw [height_bump] at eq
    obtain ⟨L,rfl⟩ := ih v (by omega)
    exact ⟨_,tally_cons L i⟩

def Shorter (a : I → G) (w : Word I) : Prop :=
  ∃ n, height w=n+1 ∧ value a w∈Sums (Set.range a) n

def SmallWords (a : I → G) (B : Nat) : Set (Word I) :=
  {w | height w≤B ∧ Shorter a w}

omit [DecidableEq I] in
theorem small_finite (a : I → G) (B : Nat) : (SmallWords a B).Finite := by
  classical
  apply (Fintype.piFinset (fun _ : I => Finset.range (B+1))).finite_toSet.subset
  intro w s
  apply Fintype.mem_piFinset.mpr
  intro i
  have r : w i≤height w := Finset.single_le_sum (f:=w)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (r.trans s.1))

theorem Shorter.grow (s : Shorter a w) (l : ∀ i, w i≤v i) : Shorter a v := by
  let u := fun i => v i - w i
  have e : v=fun i => w i+u i := funext fun i => (Nat.add_sub_of_le (l i)).symm
  obtain ⟨n,d,r⟩ := s
  refine ⟨n+height u,?_,?_⟩
  · conv_lhs => rw [e]
    rw [height,Finset.sum_add_distrib]
    change height w+height u=_
    omega
  rw [congrArg (value a) e]
  simp only [value,add_nsmul,Finset.sum_add_distrib]
  exact sum_add r (sum_of_word (w:=u) rfl)

theorem Shorter.factor (s : Shorter a w) (z : a o=0)
    (g : Short (Set.range a) B) : ∃ u∈SmallWords a B, ∀ i, u i≤w i := by
  obtain ⟨L,rfl⟩ := realize_tally w
  obtain ⟨n,d,U,l,p,r⟩ := s
  rw [tally_height] at d
  rw [tally_value] at r
  cases L with
  | nil => simp at d
  | cons i L =>
    rw [List.length_cons] at d
    rw [List.map_cons,List.sum_cons,add_comm] at r
    have c : ∀ y∈L.map a, y∈Set.range a := by
      intro y t
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
      exact ⟨j,rfl⟩
    obtain ⟨P,Q,W,u,b,k,a₁,e⟩ :=
      g.change ⟨o,z⟩ ⟨i,rfl⟩ c p (by rw [List.length_map];omega) r
    obtain ⟨V,T,f,rfl,rfl⟩ := split_map a u
    rw [List.length_map] at b k
    refine ⟨tally (i::V),⟨by rw [tally_height,List.length_cons];omega,
      V.length,tally_height _,W,k,a₁,?_⟩,?_⟩
    · rw [tally_value,List.map_cons,List.sum_cons,e,add_comm]
    intro j
    have h := (f.cons i).count_eq j
    rw [← List.cons_append,List.count_append] at h
    unfold tally
    omega

theorem detect (z : a o=0) (g : Short (Set.range a) B) :
    Standard (SmallWords a B) w ↔ ¬ Shorter a w := by
  constructor
  · intro s t
    obtain ⟨_,b,l⟩ := t.factor z g
    exact s _ b l
  exact fun p _ a l => p (a.2.grow l)

/-- For any proposed list of forbidden words, it suffices to check
soundness and coverage through the short-zero bound. -/
theorem certificate (z : a o=0) (g : Short (Set.range a) B)
    (sound : ∀ v∈F, Shorter a v)
    (cover : ∀ v∈SmallWords a B, ∃ u∈F, ∀ i, u i≤v i) :
    Standard F w ↔ ¬ Shorter a w := by
  constructor
  · intro p s
    obtain ⟨_,t,r⟩ := s.factor z g
    obtain ⟨_,l,u⟩ := cover _ t
    exact p _ l (fun i => (u i).trans (r i))
  exact fun p _ a l => p ((sound _ a).grow l)

omit [DecidableEq I] in
theorem shorter_iff (d : height w=h+1) :
    Shorter a w ↔ value a w∈Sums (Set.range a) h := by
  refine ⟨?_,fun t => ⟨_,d,t⟩⟩
  rintro ⟨n,u,l⟩
  rwa [show h=n by omega]

def Maximal (o : I) (F : Set (Word I)) : Set (Word I) :=
  {w∈Corners o F | 3≤height w ∧ ∀ i, ¬Standard F (bump w i)}

theorem maximal_finite (o : I) (f : F.Finite) : (Maximal o F).Finite :=
  (corners_finite o f).subset fun _ p => p.1

theorem maximal_iff (z : a o=0) (p : ∀ v, Standard F v ↔ ¬Shorter a v)
    (l : 2≤h) :
    Hole (Set.range a) h x ↔ ∃ w∈Maximal o F, height w=h+1 ∧ value a w=x := by
  constructor
  · intro t
    obtain ⟨w,d,rfl⟩ := word_of_sum (t.high ⟨o,z⟩)
    have b : Standard F w := by rw [p,shorter_iff d]; exact t.gap
    have u : w o=0 := Nat.eq_zero_of_not_pos fun r => t.gap (strip z d r)
    have s (i : I) : ¬Standard F (bump w i) := by
      rw [p,shorter_iff (h:=h+1) (by rw [height_bump,d]),value_bump]
      exact not_not.mpr (t.absorb _ ⟨i,rfl⟩)
    exact ⟨w,⟨⟨u,b,fun _ q => at_limit b u q (s _)⟩,by omega,s⟩,d,rfl⟩
  rintro ⟨w,⟨g,_,s⟩,d,rfl⟩
  constructor
  · rw [←shorter_iff d,←p]
    exact g.2.1
  rintro _ ⟨i,rfl⟩
  have u := s i
  rw [p,shorter_iff (h:=h+1) (by rw [height_bump,d]),value_bump] at u
  exact not_not.mp u

theorem short_holes (z : a o=0) (g : Short (Set.range a) B) (l : 2≤h) :
    Hole (Set.range a) h x ↔
      ∃ w∈Maximal o (SmallWords a B), height w=h+1 ∧ value a w=x :=
  maximal_iff z (fun _ => detect z g) l

theorem short_cutoff (z : a o=0) (g : Short (Set.range a) B) (l : 2≤N) :
    Cutoff (Set.range a) 0 N ↔ ∀ w∈Maximal o (SmallWords a B), height w≤N := by
  rw [cutoff_iff l]
  constructor
  · intro p w r
    by_contra u
    exact p (height w-1) (by omega) ⟨value a w,(short_holes z g (by omega)).mpr ⟨w,r,by omega,rfl⟩⟩
  rintro p i t ⟨x,u⟩
  obtain ⟨w,r,j,_⟩ := (short_holes z g (l.trans t)).mp u
  have := p w r
  omega

#print axioms small_finite
#print axioms Shorter.factor
#print axioms certificate
#print axioms maximal_finite
#print axioms short_holes
#print axioms short_cutoff
end AbelianSpectra.Toric
