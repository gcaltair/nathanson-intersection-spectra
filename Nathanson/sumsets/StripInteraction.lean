import StripUpper

/-!
# A prescribed integer core with a genuinely joint implication

For C={0,2,8,17,18,21} the first order always succeeds, the tail
from order 5 is initial, and successes at 3 and 4 jointly require a
success at 2. These are the only restrictions. In particular the
spectrum family is not closed under union. The cutoff 5 is the least
one, so a failure at 2 is just below the range of Upper.upper_rule.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip.Interaction
open Scalar Nathanson
universe v
variable {h i j k : Nat} {x y : Int} {X : Set Nat}

def core : Set Int := {x | x=0 ∨ x=2 ∨ x=8 ∨ x=17 ∨ x=18 ∨ x=21}

theorem mem : x∈core ↔ x=0 ∨ x=2 ∨ x=8 ∨ x=17 ∨ x=18 ∨ x=21 := Iff.rfl
theorem zero : 0∈core := .inl rfl
theorem top : 21∈core := by rw [mem]; omega
theorem interval : core ⊆ Set.Icc (0:Int) 21 :=
  fun _ t => by rw [mem] at t; rw [Set.mem_Icc]; omega
theorem finite : core.Finite := (Set.finite_Icc _ _).subset interval

theorem step :
    x∈Sums core (h+1) ↔ x∈Sums core h ∨ x-2∈Sums core h ∨ x-8∈Sums core h ∨
      x-17∈Sums core h ∨ x-18∈Sums core h ∨ x-21∈Sums core h := by
  rw [sum_succ]
  constructor
  · rintro ⟨a,t,b,g,rfl⟩
    rw [mem] at t
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [zero_add]; exact .inl g
    · exact .inr (.inl (by rwa [add_sub_cancel_left]))
    · exact .inr (.inr (.inl (by rwa [add_sub_cancel_left])))
    · exact .inr (.inr (.inr (.inl (by rwa [add_sub_cancel_left]))))
    · exact .inr (.inr (.inr (.inr (.inl (by rwa [add_sub_cancel_left])))))
    exact .inr (.inr (.inr (.inr (.inr (by rwa [add_sub_cancel_left])))))
  rintro (p|p|p|p|p|p)
  · exact ⟨0,zero,_,p,zero_add _⟩
  · exact ⟨2,mem.mpr (by omega),_,p,by omega⟩
  · exact ⟨8,mem.mpr (by omega),_,p,by omega⟩
  · exact ⟨17,mem.mpr (by omega),_,p,by omega⟩
  · exact ⟨18,mem.mpr (by omega),_,p,by omega⟩
  exact ⟨21,top,_,p,by omega⟩

abbrev two (x : Int) : Prop :=
  x=0 ∨ x=2 ∨ x=4 ∨ x=8 ∨ x=10 ∨ 16≤x ∧ x≤21 ∨ x=23 ∨ x=25 ∨ x=26 ∨ x=29 ∨
  34≤x ∧ x≤36 ∨ x=38 ∨ x=39 ∨ x=42

abbrev three (x : Int) : Prop :=
  0≤x ∧ x≤12 ∧ x%2=0 ∨ 16≤x ∧ x≤29 ∨ x=31 ∨ 33≤x ∧ x≤44 ∨ x=46 ∨ x=47 ∨
  50≤x ∧ x≤57 ∨ x=59 ∨ x=60 ∨ x=63

abbrev tail (h : Nat) (x : Int) : Prop :=
  0≤x ∧ x≤21*(h:Int) ∧ (x≥16 ∨ x%2=0) ∧ 21*(h:Int)-x≠1 ∧
    21*(h:Int)-x≠2 ∧ 21*(h:Int)-x≠5

abbrev four (x : Int) : Prop := tail 4 x ∧ x≠66

set_option maxHeartbeats 800000 in
theorem row_two : x∈Sums core 2 ↔ two x := by
  rw [show 2=1+1 from rfl,step]
  simp only [sum_one,mem]
  unfold two
  omega

set_option maxHeartbeats 800000 in
theorem row_three : x∈Sums core 3 ↔ three x := by
  rw [show 3=2+1 from rfl,step]
  simp only [row_two]
  unfold two three
  omega

set_option maxHeartbeats 800000 in
theorem row_four : x∈Sums core 4 ↔ four x := by
  rw [show 4=3+1 from rfl,step]
  simp only [row_three]
  unfold three four tail
  omega

set_option maxHeartbeats 800000 in
theorem row_five : x∈Sums core 5 ↔ tail 5 x := by
  rw [show 5=4+1 from rfl,step]
  simp only [row_four]
  unfold four tail
  omega

theorem tail_core (t : tail h x) (g : y∈core) : tail (h+1) (x+y) := by
  rw [mem] at g
  unfold tail at *
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem row_tail (l : 5≤h) : x∈Sums core h ↔ tail h x := by
  induction h, l using Nat.le_induction generalizing x with
  | base => exact row_five
  | succ h p ih =>
    constructor
    · rintro t
      obtain ⟨a,u,b,v,rfl⟩ := sum_succ.mp t
      rw [add_comm a b]
      exact tail_core (ih.mp v) u
    intro t
    rw [step]
    by_cases a : x≤21*(h:Int)-6
    · exact .inl (ih.mpr (by unfold tail at *; omega))
    exact .inr (.inr (.inr (.inr (.inr (ih.mpr (by unfold tail at *; omega))))))

theorem cutoff : Cutoff core 0 5 := by
  refine ⟨by omega,by omega,?_⟩
  intro h l x s
  have a := (row_tail (by omega : 5≤h+1)).mp (s 0 zero)
  have b := (row_tail (by omega : 5≤h+1)).mp (s 21 top)
  apply (row_tail l).mpr
  unfold tail at *
  omega

theorem only_gap (g : x∉Sums core 2) (t : ∀ y∈core, x+y∈Sums core 3) : x=33 := by
  have a := row_three.mp (t 0 zero)
  have b := row_three.mp (t 2 (mem.mpr (by omega)))
  have c := row_three.mp (t 8 (mem.mpr (by omega)))
  have d := row_three.mp (t 17 (mem.mpr (by omega)))
  have e := row_three.mp (t 18 (mem.mpr (by omega)))
  have f := row_three.mp (t 21 top)
  rw [row_two] at g
  unfold two three at *
  omega

theorem gap₆ : (6:Int)∉Sums core 2 := by rw [row_two]; decide
theorem gap₃₃ : (33:Int)∉Sums core 2 := by rw [row_two]; decide
theorem gap₁₄ : (14:Int)∉Sums core 3 := by rw [row_three]; decide
theorem gap₆₆ : (66:Int)∉Sums core 4 := by rw [row_four]; decide

theorem extend₆ (s : x∈core) : 6+x∈Sums core 3 ∨ 6+x=14 := by
  rw [mem] at s
  rw [row_three]
  unfold three
  omega
theorem extend₃₃ (s : x∈core) : 33+x∈Sums core 3 := by
  rw [mem] at s
  rw [row_three]
  unfold three
  omega
theorem extend₁₄ (s : x∈core) : 14+x∈Sums core 4 := by
  rw [mem] at s
  rw [row_four]
  unfold four tail
  omega
theorem extend₆₆ (s : x∈core) : 66+x∈Sums core 5 := by
  rw [mem] at s
  rw [row_five]
  unfold tail
  omega

theorem optimal {n : Nat} (p : Cutoff core 0 n) : 5≤n := by
  apply Nat.le_of_not_gt
  exact fun a => gap₆₆ (p.recover 4 (by omega) 66 (fun _ u => extend₆₆ u))

def Patterns : Set (Set Nat) :=
  {X | 0∉X ∧ 1∈X ∧ InitialTail (fun h => h∈X) 5 ∧ (3∈X → 4∈X → 2∈X)}

theorem joint {Q : Type v} {A : Q → Set Int}
    (c : (⋂ i,A i)=core) (r : SumSpectrum A=X)
    (a : 3∈X) (b : 4∈X) : 2∈X := by
  by_contra z
  obtain ⟨w,p,g,t⟩ := required c r
  have q := g 2 (show w 2∈Requests core X w 2 from .inr ⟨by omega,z,rfl⟩)
  have e : w 2=33 := by
    refine only_gap (p.outside 2 (by omega) z) (fun y l => t 3 a (fun i => ?_))
    exact sum_add (q i) (sum_one.mpr (Set.mem_iInter.mp (c.symm ▸ l) i))
  have f : w 2+w 2∈Sums core 4 := t 4 b (fun i => sum_add (q i) (q i))
  rw [e] at f
  exact gap₆₆ f

inductive Extra (X : Set Nat) : Nat → Int → Prop
| six : 2∉X → 3∉X → Extra X 2 6
| thirty : 2∉X → 3∈X → Extra X 2 33
| fourteen : 3∉X → Extra X 3 14
| sixty : 4∉X → Extra X 4 66

def Allowed (X : Set Nat) (h : Nat) (x : Int) : Prop :=
  x∈Sums core h ∨ Extra X h x

theorem Extra.gap (g : Extra X h x) : x∉Sums core h := by
  cases g with
  | six => exact gap₆
  | thirty => exact gap₃₃
  | fourteen => exact gap₁₄
  | sixty => exact gap₆₆

theorem Extra.missing (g : Extra X h x) : h∉X := by
  cases g <;> assumption

theorem Allowed.letter (a : Allowed X h x) (b : y∈core) : Allowed X (h+1) (x+y) := by
  rcases a with p|g
  · exact .inl (sum_add p (sum_one.mpr b))
  cases g with
  | six _ s =>
    rcases extend₆ b with u|u
    · exact .inl u
    rw [u]
    exact .inr (.fourteen s)
  | thirty => exact .inl (extend₃₃ b)
  | fourteen => exact .inl (extend₁₄ b)
  | sixty => exact .inl (extend₆₆ b)

theorem Allowed.right (a : Allowed X h x) (b : y∈Sums core k) : Allowed X (h+k) (x+y) := by
  induction k generalizing y with
  | zero =>
    rw [sum_zero.mp b,add_zero x,Nat.add_zero]
    exact a
  | succ k ih =>
    obtain ⟨c,p,d,u,rfl⟩ := sum_succ.mp b
    rw [←Nat.add_assoc,add_comm c d,←add_assoc x d c]
    exact (ih u).letter p

theorem Allowed.plus (p : X∈Patterns) (a : Allowed X h x) (b : Allowed X k y)
    (l : h+k≤5) : Allowed X (h+k) (x+y) := by
  rcases a with s|s
  · rw [Nat.add_comm h k, add_comm x y]
    exact b.right s
  rcases b with g|g
  · exact Allowed.right (.inr s) g
  cases s <;> cases g <;> try first | omega | contradiction
  · exact .inl (row_four.mpr (by decide))
  · exact .inl (row_five.mpr (by decide))
  · refine .inr (.sixty ?_)
    intro f
    apply (show 2∉X by assumption)
    exact p.2.2.2 (by assumption) f
  · exact .inl (row_five.mpr (by decide))

noncomputable def pick (X : Set Nat) (h : Nat) : Int := by
  classical
  exact if h=2 then (if 3∈X then 33 else 6) else
    if h=3 then 14 else if h=4 then 66 else 0

theorem picked (b : Below (X∩upto 5) h) (l : 1<h) (r : h∉X∩upto 5) :
    Extra X h (pick X h) := by
  classical
  obtain ⟨j,⟨a,(s : j≤5)⟩,u⟩ := b
  have t : h∉X := fun e => r ⟨e,u.trans s⟩
  have v : h≠j := fun w => t (w.symm ▸ a)
  rcases (show h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl
  · by_cases w : 3∈X
    · simpa [pick,w] using Extra.thirty t w
    simpa [pick,w] using Extra.six t w
  · simpa [pick] using Extra.fourteen t
  simpa [pick] using Extra.sixty t

theorem picks (p : X∈Patterns) : pick X∈Picks core (X∩upto 5) 5 := by
  refine ⟨fun t => p.1 t.1,⟨p.2.1,by show 1≤5; omega⟩,?_,?_,
    fun _ b l r => (picked b l r).gap⟩
  · intro i
    rw [row_five]
    unfold pick
    split_ifs <;> decide
  intro i l
  unfold pick
  split_ifs <;> omega

theorem allowed (p : X∈Patterns)
    (g : Gen (Seed core (X∩upto 5) (pick X)) 0 ∅ h x) (l : h≤5) : Allowed X h x := by
  induction g with
  | zero => exact .inl (sums_zero _)
  | scalar t => exact False.elim t
  | given t =>
    rcases t with ⟨_,⟨rfl,g⟩|⟨i,r,rfl⟩⟩
    · exact .inl (sum_one.mpr g)
    exact .inr (picked (by assumption) i r)
  | add _ _ a b => exact Allowed.plus p (a (by omega)) (b (by omega)) l

theorem feasible (p : X∈Patterns) : X∈Rule core 5 := by
  refine ⟨p.2.2.1,pick X,picks p,?_⟩
  intro k v y g
  exact (allowed p g v.2).resolve_right fun w => w.missing v.1

theorem rule (Q : Type v) [Infinite Q] :
    SumH Q core=Patterns ∧ SumHstar core=Patterns := by
  have a := criterion Q (modulus_zero (AddMonoidHom.id Int) 1 Int.one_pos)
    finite zero cutoff
  have b : Rule core 5=Patterns := by
    refine Set.Subset.antisymm ?_ (fun _ p => feasible p)
    intro X p
    have q : X∈SumHstar core := by rw [a.2]; exact p
    obtain ⟨A,_,c,r⟩ := q
    obtain ⟨_,g,_,_⟩ := required c r
    exact ⟨g.zero,g.one,p.1,joint c r⟩
  exact ⟨a.1.trans b,a.2.trans b⟩

def NotUnion (S : Set (Set Nat)) : Prop :=
  ({1,3}:Set Nat)∈S ∧ ({1,4}:Set Nat)∈S ∧ (({1,3}:Set Nat)∪{1,4})∉S

theorem not_union : NotUnion Patterns := by
  refine ⟨⟨by decide,by decide,?_,fun _ b =>
    False.elim ((by decide : 4∉({1,3}:Set Nat)) b)⟩,
    ⟨by decide,by decide,?_,fun a _ =>
    False.elim ((by decide : 3∉({1,4}:Set Nat)) a)⟩,?_⟩
  · intro i j l u y
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at y
    omega
  · intro i j l u y
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at y
    omega
  exact fun p => (by decide : 2∉(({1,3}:Set Nat)∪{1,4})) (p.2.2.2 (by decide) (by decide))

theorem counterexample (Q : Type v) [Infinite Q] :
    NotUnion (SumH Q core) ∧ NotUnion (SumHstar core) := by
  rw [(rule Q).1,(rule Q).2]
  exact ⟨not_union,not_union⟩

#print axioms row_tail
#print axioms cutoff
#print axioms optimal
#print axioms joint
#print axioms rule
#print axioms counterexample
end AbelianSpectra.Strip.Interaction
