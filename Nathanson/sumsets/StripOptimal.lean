import StripSpectra
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max

/-!
# Sharp integer horizons, closed formulas, and independent failures

For every diameter d and cardinality k with 4 ≤ k ≤ d-1 the set
{0,1} ∪ [a+1,d], a = d+2-k, admits exactly one failed order a-1.
In fact precisely one extra common sum occurs at this order.
By contrast, every two- or three-point integer set has only initial
segments as spectra.  The uniform threshold is recorded in optimal.

The theorem ladder_rule gives a complete set of two-order implications
for unions of intervals with arithmetic-progression endpoints.  In
particular, intervals treats every union of two integer intervals.
The theorem sparse_rule gives a different explicit formula for
{0,1,m,m+2}.  For m = 2n+2 this family realizes all 2^n choices of
failures in [n+1,2n] with success at every other order.  The theorem
maximal_block identifies exactly the independently variable positions,
and minimum proves that four letters are necessary.

All statements refer to the fixed core in the group of integers.
The proofs use strict sequences and allow every infinite index type.

## Proof guide

For the sharp example with C = {0,1} ∪ [a+1,d], the integer a cannot
be a sum of a-1 letters.  Both a+C and {2a} are absorbed at their
required orders, so adding the single request (a-1,a) gives an additive
table.  Exact realization supplies a strict chain.  With at most three
letters, compare length h+1 representations of y and y+d.  Unless the
first uses 0 or the second uses d, every letter used in the first is
at least every letter used in the second, an impossibility.

For the intervals [im, im+r+it] with 0≤i≤b, order h has intervals
[im, im+hr+it] with 0≤i≤hb.  If order h fails and k>h succeeds, a
common extra value lies in a gap after some interval i.  Adding any of
0,...,(k-h)r to that common value must give a k-sum.  The gap must
therefore close by order k.  The condition is precisely
  i < hb,    hr+it+1 < m ≤ kr+it+1.
For sufficiency, use the last point im+m-1 of a suitable gap, choosing
the gap for the first subsequent successful order.  At each later
success all values from im to the right endpoint are covered.  This
also handles sums using several requests, by applying the same bound
to just one of them.  A failure with no later success can use -1.

For {0,1,m,m+2}, the h-sumset still contains each [im, im+h+i] for
i<h.  With i high letters there is room for h-i low letters, filling
both parities.  Only the last interval, i=h, can lose points.  No
recoverable common extra value can be at least hm, since adjoining
copies of m+2 then forces copies of that very letter in every longer
representation.  Distances at most m from the right endpoint of a
sumset must be even, and all such even distances occur at order k
once 2k≥m.  This gives precisely the additional implication in
dense_equiv.  To avoid any interference between failures, use hm-2
when m>2h+1, and im+m-1 with i=min(h-2,m-h-2) otherwise.  The first
has even distance from the right endpoint and the second has distance
larger than m.  These alternatives are preserved under addition, so
the scalar-free realization works for all selected failures at once.
-/

set_option autoImplicit false
namespace AbelianSpectra.Strip.Optimal
open Scalar Nathanson
universe u v
variable {a d k h N : Nat} {x : Int}

def core (a d : Nat) : Finset Int :=
  insert 0 (insert 1 (Finset.Icc ((a:Int)+1) (d:Int)))

theorem mem_core : x∈core a d ↔ x=0 ∨ x=1 ∨ (a:Int)+1≤x ∧ x≤d := by
  simp only [core,Finset.mem_insert,Finset.mem_Icc]

theorem size (pa : 3≤a) (pd : a+2≤d) : (core a d).card=d+2-a := by
  have f : (1:Int) ∉ Finset.Icc ((a:Int)+1) (d:Int) := by
    rw [Finset.mem_Icc]
    omega
  have g : (0:Int) ∉ insert 1 (Finset.Icc ((a:Int)+1) (d:Int)) := by
    rw [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [core,Finset.card_insert_of_notMem g,Finset.card_insert_of_notMem f,Int.card_Icc]
  omega

theorem onset_eq (pa : 3≤a) (pd : a+2≤d) : onset (core a d) d=a := by
  rw [onset,size pa pd]
  omega

theorem ends (pa : 3≤a) (pd : a+2≤d) :
    0∈core a d ∧ (d:Int)∈core a d ∧ ∀ y∈core a d, 0≤y ∧ y≤d := by
  refine ⟨mem_core.mpr (.inl rfl),mem_core.mpr (by omega),fun y t => ?_⟩
  rw [mem_core] at t
  omega

theorem cutoff_core (pa : 3≤a) (pd : a+2≤d) :
    Cutoff (core a d : Set Int) 0 a := by
  obtain ⟨z,t,l⟩ := ends pa pd
  have c := integer_cutoff z t (by omega) l
  rwa [onset_eq pa pd,max_eq_right (by omega)] at c

theorem small_sum (u : x∈Sums (core a d : Set Int) h) :
    0≤x ∧ (x≤h ∨ (a:Int)<x) := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp u]; omega
  | succ h ih =>
    obtain ⟨c,s,y,t,rfl⟩ := sum_succ.mp u
    have := ih t
    have := mem_core.mp s
    omega

theorem ones (i a d : Nat) : (i:Int)∈Sums (core a d : Set Int) i := by
  have s := sum_repeat i (show 1∈(core a d : Set Int) from mem_core.mpr (.inr (.inl rfl)))
  rwa [nsmul_eq_mul,mul_one] at s

theorem gap (pa : 3≤a) (d : Nat) : (a:Int)∉Sums (core a d : Set Int) (a-1) := by
  intro s
  have := small_sum s
  omega

theorem absorb (pa : 3≤a) (pd : a+2≤d) (t : x∈(core a d : Set Int)) :
    (a:Int)+x∈Sums (core a d : Set Int) a := by
  have z : 0∈(core a d : Set Int) := mem_core.mpr (.inl rfl)
  rcases mem_core.mp t with rfl|rfl|⟨lo,hi⟩
  · rw [add_zero]; exact ones _ _ _
  · exact pad_zero z (sum_one.mpr (mem_core.mpr (by omega))) (by omega)
  rcases lt_or_eq_of_le hi with l|rfl
  · have u : x+1∈(core a d : Set Int) := mem_core.mpr (by omega)
    have s := sum_add (ones (a-1) a d) (sum_one.mpr u)
    rwa [show ((a-1:Nat):Int)+(x+1)=(a:Int)+x by omega,
      show a-1+1=a by omega] at s
  have u : (a:Int)+1∈(core a d : Set Int) := mem_core.mpr (by omega)
  have v : (d:Int)-1∈(core a d : Set Int) := mem_core.mpr (by omega)
  rw [show (a:Int)+d=((a:Int)+1)+((d:Int)-1) by omega]
  exact pad_zero z (sum_add (sum_one.mpr u) (sum_one.mpr v)) (by omega)

theorem isolated (pa : 3≤a) (pd : a+2≤d) :
    Isolated {0} (a-1) (a-1) (core a d : Set Int) (a:Int) := by
  have z : 0∈(core a d : Set Int) := mem_core.mpr (.inl rfl)
  refine ⟨(core a d).finite_toSet,z,fun _ _ _ t _ => t,?_,?_,?_⟩
  · rintro _ rfl
    rw [sub_zero]
    exact gap pa d
  · rw [show a-1+1=a by omega]
    exact fun _ p => absorb pa pd p
  have u : (a:Int)+1∈(core a d : Set Int) := mem_core.mpr (by omega)
  rw [show (a:Int)+a=(((a-1:Nat):Int)+((a:Int)+1)) by omega]
  exact pad_zero z (sum_add (ones (a-1) a d) (sum_one.mpr u)) (by omega)

def except (n : Nat) : Set Nat := {h | 0<h ∧ h≠n}

theorem exact_chain (pa : 3≤a) (pd : a+2≤d) :
    ∃ L : Nat → Set Int, Strict L ∧ (⋂ i, L i)=(core a d : Set Int) ∧
      Common L = Extra (core a d : Set Int) (a-1) (a:Int) ∧
      SumSpectrum L = except (a-1) := by
  have t := (isolated pa pd).table (by omega)
  have r : Exact.Ready (Extra (core a d : Set Int) (a-1) (a:Int)) 0 := by
    have o : (0:Int)∈Extra (core a d : Set Int) (a-1) (a:Int) 0 ∩ multiples Int 0 :=
      ⟨t.neutral 0,0,nsmul_zero _⟩
    refine ⟨⟨t.finite,t.base,t.plus⟩,⟨0,o⟩,?_⟩
    intro h y _
    unfold Admissible
    rw [zero_nsmul]
    exact pad_zero o (sums_zero _) (Nat.zero_le _)
  obtain ⟨L,s,g⟩ := r.realize (modulus_zero (AddMonoidHom.id Int) 1 (by exact Int.one_pos))
  change Common L = _ at g
  have w : (⋂ i, L i)=(core a d : Set Int) := by
    rw [← common_one,g,extra_one _ _ (by omega)]
  refine ⟨L,s,w,g,Set.ext fun h => ?_⟩
  rw [spectrum_iff w,g]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro u rfl
    exact gap pa d (u (.inr ⟨rfl,rfl⟩))
  exact fun n _ p => p.resolve_right (fun e => n e.1)

theorem sharp (Q : Type v) [Infinite Q] (pa : 3≤a) (pd : a+2≤d) :
    except (a-1)∈SumHstar (core a d : Set Int) ∧
    except (a-1)∈SumH Q (core a d : Set Int) := by
  obtain ⟨L,s,w,_,e⟩ := exact_chain pa pd
  have g : except (a-1)∈SumHstar (core a d : Set Int) := ⟨L,as_chain s,w,e⟩
  exact ⟨g,sums_two.mpr (Compression.indexed_of_chain (core a d).finite_toSet
    (infinite_iff.mpr inferInstance) (sums_six.mp g))⟩

/-- A pair of length h+1 representations, in increasing order of value,
contains either a zero on the left or the top letter on the right if
there are no two distinct interior letters. -/
theorem exchange {C : Set Int} {b y : Int}
    (p : ∀ u∈C, ∀ v∈C, u≠0 → v≠b → v≤u)
    (s : x∈Sums C (h+1)) (t : y∈Sums C (h+1)) (l : x<y) :
    x∈Sums C h ∨ y-b∈Sums C h := by
  induction h generalizing x y with
  | zero =>
    by_cases e : x=0
    · exact .inl (sum_zero.mpr e)
    by_cases f : y=b
    · exact .inr (sum_zero.mpr (sub_eq_zero.mpr f))
    exact False.elim (l.not_ge (p _ (sum_one.mp s) _ (sum_one.mp t) e f))
  | succ h ih =>
    obtain ⟨u,g,w,i,rfl⟩ := sum_succ.mp s
    obtain ⟨v,k,z,j,rfl⟩ := sum_succ.mp t
    by_cases e : u=0
    · rw [e,zero_add]; exact .inl i
    by_cases f : v=b
    · rw [f,add_comm b z,add_sub_cancel_right]; exact .inr j
    have := p _ g _ k e f
    rcases ih i j (by omega) with r|r
    · exact .inl (sum_succ.mpr ⟨u,g,w,r,rfl⟩)
    exact .inr (sum_succ.mpr ⟨v,k,z-b,r,by omega⟩)

theorem three_cutoff {A : Finset Int} {b : Int}
    (m : 0∈A) (g : b∈A) (u : ∀ y∈A, 0≤y ∧ y≤b) (c : A.card≤3) :
    Cutoff (A : Set Int) 0 2 := by
  have p : ∀ x∈(A:Set Int), ∀ y∈(A:Set Int), x≠0 → y≠b → y≤x := by
    intro x t y s i j
    have := u x t
    have := u y s
    by_contra r
    have a : ({0,x,y,b} : Finset Int) ⊆ A := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m,t,s,g⟩
    have w := Finset.card_le_card a
    have z : (0:Int) ∉ ({x,y,b} : Finset Int) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have three : ({x,y,b} : Finset Int).card=3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨by omega,by omega,by omega⟩
    rw [Finset.card_insert_of_notMem z,three] at w
    omega
  refine ⟨by omega,by omega,?_⟩
  intro n _ x l
  have f : x∈Sums (A : Set Int) (n+1) := by simpa only [add_zero] using l 0 m
  have e := (u b g).1
  by_cases z : b=0
  · obtain ⟨y,v,w,t,h⟩ := sum_succ.mp f
    have := u y v
    rwa [show x=w by omega]
  have a := exchange p f (l b g) (by omega)
  rwa [add_sub_cancel_right,or_self] at a

def Segments : Set (Set Nat) := {X | 0∉X ∧ 1∈X ∧ InitialTail (fun h => h∈X) 1}

theorem rule_two {G : Type u} [AddCommGroup G] {C : Set G} (z : 0∈C) : Rule C 2=Segments := by
  ext X
  constructor
  · rintro ⟨t,w,p,_⟩
    refine ⟨fun v => p.1 ⟨v,by exact Nat.zero_le _⟩,p.2.1.1,?_⟩
    intro i j x l s
    by_cases h : i=1
    · exact h.symm ▸ p.2.1.1
    exact t i j (by omega) l s
  rintro ⟨m,o,t⟩
  let Y := X∩upto 2
  have no : ∀ i, Below Y i → 1<i → i∉Y → False := by
    rintro i ⟨j,q,r⟩ p u
    exact u ⟨t i j p.le r q.1,r.trans q.2⟩
  have p : (fun _ => (0:G))∈Picks C Y 2 :=
    ⟨fun n => m n.1,⟨o,le_of_lt Nat.one_lt_two⟩,fun _ => pad_zero z (sums_zero _) (by omega),
      fun _ _ => rfl,fun i q h g => False.elim (no i q h g)⟩
  refine ⟨fun i j l => t i j (by omega),fun _ => 0,p,?_⟩
  intro h _ x s
  apply Gen.in_set s _ (Set.empty_subset _)
  rintro i y ⟨b,⟨rfl,u⟩|⟨v,g,_⟩⟩
  · exact sum_one.mpr u
  exact False.elim (no i b v g)

theorem three_rule (Q : Type v) [Infinite Q] {A : Finset Int} {b : Int}
    (m : 0∈A) (g : b∈A) (u : ∀ y∈A, 0≤y ∧ y≤b) (c : A.card≤3) :
    SumH Q (A : Set Int)=Segments ∧ SumHstar (A : Set Int)=Segments := by
  have r := criterion Q (modulus_zero (AddMonoidHom.id Int) 1 Int.one_pos)
    A.finite_toSet m (three_cutoff m g u c)
  rwa [rule_two (show 0∈(A:Set Int) from m)] at r

/-- The least positive order after which no recovery can occur,
uniformly for fixed diameter and fixed number of elements. -/
def radius (d k : Nat) : Nat := if k≤3 ∨ d≤k then 1 else d+2-k

def Class (d k : Nat) (A : Finset Int) :=
  A.card=k ∧ 0∈A ∧ (d:Int)∈A ∧ ∀ y∈A, 0≤y ∧ y≤d

def Horizon (P : Set (Set Nat)) (N : Nat) :=
  ∀ X∈P, InitialTail (fun h => h∈X) N

theorem Horizon.up {P : Set (Set Nat)} (r : Horizon P h) (p : h≤N) : Horizon P N :=
  fun X u i j l => r X u i j (p.trans l)

theorem upper (Q : Type v) [Infinite Q] {A : Finset Int} (hd : 0<d) (c : Class d k A) :
    Horizon (SumH Q (A : Set Int)) (radius d k) ∧
    Horizon (SumHstar (A : Set Int)) (radius d k) := by
  obtain ⟨s,m,g,p⟩ := c
  have r : Horizon Segments 1 := fun _ a => a.2.2
  by_cases u : k≤3
  · obtain ⟨t,v⟩ := three_rule Q m g p (by omega)
    rw [t,v,radius,ite_eq_left (.inl u)]
    exact ⟨r,r⟩
  obtain ⟨t,v⟩ := integer_rule Q m g (by omega) p
  rw [t,v,onset,Int.toNat_natCast,s,radius]
  by_cases b : d≤k
  · rw [ite_eq_left (.inr b),max_eq_left (by omega),rule_two (show 0∈(A:Set Int) from m)]
    exact ⟨r,r⟩
  rw [ite_eq_right (not_or.mpr ⟨u,b⟩),max_eq_right (by omega)]
  exact ⟨fun _ a => a.1,fun _ a => a.1⟩

theorem lower (pa : 3≤a) (t : InitialTail (fun i => i∈except (a-1)) N) : a≤N := by
  by_contra u
  have r := t (a-1) a (by omega) (by omega) ⟨by omega,by omega⟩
  exact r.2 rfl

/-- Both questions have the same optimal uniform positive tail threshold. -/
theorem optimal (Q : Type v) [Infinite Q] (hd : 0<d) (n : 0<N) :
    ((∀ A, Class d k A → Horizon (SumH Q (A : Set Int)) N) ↔ radius d k ≤ N) ∧
    ((∀ A, Class d k A → Horizon (SumHstar (A : Set Int)) N) ↔ radius d k ≤ N) := by
  have note : radius d k ≤ 1 ∨ (3≤radius d k ∧ radius d k+2≤d ∧
      d+2-radius d k=k) := by
    unfold radius
    split <;> omega
  refine ⟨⟨?_,fun s _ c => (upper Q hd c).1.up s⟩,
    ⟨?_,fun s _ c => (upper Q hd c).2.up s⟩⟩
  · intro w
    rcases note with p|⟨p,q,r⟩
    · omega
    exact lower p (w _ ⟨(size p q).trans r,ends p q⟩ _ (sharp Q p q).2)
  intro w
  rcases note with p|⟨p,q,r⟩
  · omega
  exact lower p (w _ ⟨(size p q).trans r,ends p q⟩ _ (sharp Q p q).1)

/-!
## Two independent initial segments

For rectangular progressions in the integers the answer is even simpler.
In the orders 1 through N-1 and separately in the orders from N onwards,
one may choose any initial segment, subject only to including order 1.
The next lemmas give the general criterion used for those examples.
-/

def Divided (N : Nat) : Set (Set Nat) :=
  {X | 0∉X ∧ 1∈X ∧
    (∀ i j, 1≤i → i≤j → j<N → j∈X → i∈X) ∧ InitialTail (fun h => h∈X) N}

theorem divided_two : Divided 2=Segments := by
  ext X
  constructor
  · rintro ⟨s,w,_,t⟩
    refine ⟨s,w,fun i j l u g => ?_⟩
    rcases le_or_gt 2 i with h|h
    · exact t i j h u g
    rwa [show i=1 by omega]
  rintro ⟨s,w,t⟩
  exact ⟨s,w,fun i j l u _ => t i j l u,fun i j l => t i j (by omega)⟩

theorem interval_bound (p : x∈Sums (Set.Icc (0:Int) d) h) :
    0≤x ∧ x≤(↑(h*d):Int) := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp p]; omega
  | succ h ih =>
    obtain ⟨y,⟨m,n⟩,z,t,rfl⟩ := sum_succ.mp p
    have := ih t
    rw [Nat.succ_mul]
    omega

/-!
## Progressions of intervals whose lengths increase linearly

C consists of all intervals [im, im+r+it] with 0 ≤ i ≤ b.  The set
hC is obtained by replacing b by hb and r by hr.  If the gap after
interval i in hC is open, its last missing value is im+m-1.  As soon
as the gap closes at order k, every value between this witness and
the far endpoint belongs to kC.
-/

variable {m b r t i j : Nat}

def Ladder (m b r t : Nat) : Set Int :=
  {x | ∃ i s : Nat, i≤b ∧ s≤r+i*t ∧ x=(↑(i*m+s):Int)}

def width (m b r t : Nat) : Nat := b*m+(r+b*t)

theorem ladder_interval (m b r t : Nat) :
    Ladder m b r t ⊆ Set.Icc (0:Int) (width m b r t:Int) := by
  rintro _ ⟨i,s,p,q,rfl⟩
  have := Nat.mul_le_mul_right m p
  have := Nat.mul_le_mul_right t p
  unfold width
  exact ⟨by omega,by omega⟩

theorem ladder_zero (m b r t : Nat) : 0∈Ladder m b r t :=
  ⟨0,0,Nat.zero_le _,Nat.zero_le _,by simp⟩

theorem ladder_top (m b r t : Nat) : (width m b r t:Int)∈Ladder m b r t :=
  ⟨b,r+b*t,le_rfl,le_rfl,rfl⟩

theorem ladder_sums (m b r t h : Nat) :
    Sums (Ladder m b r t) h=Ladder m (h*b) (h*r) t := by
  induction h with
  | zero =>
    ext x
    rw [sum_zero,Nat.zero_mul,Nat.zero_mul]
    refine ⟨fun p => p.symm ▸ ladder_zero m 0 0 t,?_⟩
    rintro ⟨i,s,p,q,rfl⟩
    rw [Nat.eq_zero_of_le_zero p,Nat.zero_mul] at q ⊢
    omega
  | succ h ih =>
    ext x
    rw [sum_succ,ih,Nat.succ_mul,Nat.succ_mul]
    constructor
    · rintro ⟨_,⟨i,s,p,q,rfl⟩,_,⟨j,u,v,w,rfl⟩,rfl⟩
      exact ⟨i+j,s+u,by omega,by rw [Nat.add_mul]; omega,by rw [Nat.add_mul]; omega⟩
    rintro ⟨i,s,p,q,rfl⟩
    let j := min i b
    let u := min s (r+j*t)
    have h1 : j+(i-j)=i := by unfold j; omega
    have h2 : u+(s-u)=s := by unfold u; omega
    have g (a : Nat) : j*a+(i-j)*a=i*a := by rw [← Nat.add_mul,h1]
    refine ⟨_,⟨j,u,min_le_right _ _,min_le_right _ _,rfl⟩,_,
      ⟨i-j,s-u,by unfold j; omega,?_,rfl⟩,?_⟩
    · have := g t
      unfold u
      omega
    have := g m
    omega

theorem width_mul (h m b r t : Nat) :
    h*width m b r t=h*b*m+(h*r+h*b*t) := by
  rw [width,Nat.mul_add,Nat.mul_add,Nat.mul_assoc h b m,Nat.mul_assoc h b t]

theorem ladder_full (p : 0<m) (q : m≤h*r+i*t+1) (s : (↑(i*m):Int)≤x)
    (u : x≤(↑(h*width m b r t):Int)) : x∈Sums (Ladder m b r t) h := by
  rw [ladder_sums]
  rw [width_mul] at u
  have g : i≤x.toNat/m := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have d := Nat.mod_add_div x.toNat m
  rw [Nat.mul_comm m] at d
  by_cases w : x.toNat/m≤h*b
  · have := Nat.mod_lt x.toNat p
    have := Nat.mul_le_mul_right t g
    exact ⟨x.toNat/m,x.toNat%m,w,by omega,by omega⟩
  have z := Nat.mul_le_mul_right m (le_of_not_ge w)
  exact ⟨h*b,x.toNat-h*b*m,le_rfl,by omega,by omega⟩

theorem ladder_gap {s : Nat} (q : h*r+i*t<s) (p : s<m) (b : Nat) :
    (↑(i*m+s):Int)∉Sums (Ladder m b r t) h := by
  rw [ladder_sums]
  rintro ⟨j,v,_,a,w⟩
  rcases le_or_gt j i with u|u
  · have := Nat.mul_le_mul_right m u
    have := Nat.mul_le_mul_right t u
    omega
  have z := Nat.mul_le_mul_right m u
  rw [Nat.succ_mul] at z
  omega

theorem ladder_missing (p : 0<m) (s : 0≤x) (u : x≤(↑(h*width m b r t):Int))
    (a : x∉Sums (Ladder m b r t) h) :
    ∃ i j : Nat, i<h*b ∧ h*r+i*t<j ∧ j<m ∧ x=(↑(i*m+j):Int) := by
  rw [ladder_sums] at a
  rw [width_mul] at u
  have d := Nat.mod_add_div x.toNat m
  rw [Nat.mul_comm m] at d
  have l : x.toNat/m<h*b := by
    by_contra w
    have z := Nat.mul_le_mul_right m (le_of_not_gt w)
    exact a ⟨h*b,x.toNat-h*b*m,le_rfl,by omega,by omega⟩
  refine ⟨_,_,l,?_,Nat.mod_lt x.toNat p,by omega⟩
  exact Nat.lt_of_not_ge (fun g => a ⟨_,_,l.le,g,by omega⟩)

def Opens (m b r t h k : Nat) :=
  ∃ i : Nat, i<h*b ∧ h*r+i*t+1<m ∧ m≤k*r+i*t+1

/-- The allowed spectra are specified solely by two-order implications. -/
def Patterns (m b r t : Nat) : Set (Set Nat) :=
  {X | 0∉X ∧ 1∈X ∧ ∀ h k, 1<h → h≤k → h∉X → k∈X → Opens m b r t h k}

theorem ladder_next {k : Nat} (p : 0<m)
    (g : x∉Sums (Ladder m b r t) h)
    (v : ∀ c∈Sums (Ladder m b r t) (k-h), x+c∈Sums (Ladder m b r t) k) :
    Opens m b r t h k := by
  have u := interval_bound (sum_mono (v 0
    (pad_zero (ladder_zero m b r t) (sums_zero _) (Nat.zero_le _))) (ladder_interval m b r t))
  have z := interval_bound (sum_mono (v _ (sum_repeat (k-h)
    (ladder_top m b r t))) (ladder_interval m b r t))
  rw [nsmul_eq_mul,← Nat.cast_mul,Nat.sub_mul] at z
  obtain ⟨i,j,a,d,w,rfl⟩ := ladder_missing p (by omega) (by omega) g
  refine ⟨i,a,by omega,?_⟩
  by_contra e
  let y := k*r+i*t+1-j
  have s : (y:Int) ∈ Sums (Ladder m b r t) (k-h) := by
    rw [ladder_sums]
    refine ⟨0,y,Nat.zero_le _,?_,by simp⟩
    rw [Nat.sub_mul]
    unfold y
    omega
  have t₁ : k*r+i*t<j+y := by unfold y; omega
  have t₂ : j+y<m := by unfold y; omega
  exact ladder_gap t₁ t₂ b (by rw [← Nat.add_assoc,Nat.cast_add]; exact v _ s)

theorem necessary {Q : Type v} {A : Q → Set Int} (p : 0<m)
    (c : (⋂ q, A q)=Ladder m b r t) : SumSpectrum A∈Patterns m b r t := by
  have f := (required c rfl).choose_spec
  refine ⟨f.1.zero,f.1.one,?_⟩
  intro h k q u a j
  refine ladder_next p (f.1.outside h q a) ?_
  have w := f.2.1 h (.inr ⟨q,a,rfl⟩)
  intro y v
  refine f.2.2 k j (fun i => ?_)
  have s := sum_add (w i) (sum_mono v (fun _ e => Set.mem_iInter.mp (c.symm ▸ e) i))
  rwa [Nat.add_sub_of_le u] at s

variable {C : Set Int} {X : Set Nat} {w : Nat → Int}

/-- An additive restriction on the distance from the upper endpoint. -/
structure Deficits (C : Set Int) (d : Nat) (P : Int → Prop) : Prop where
  zero : P 0
  letter : ∀ y∈C, P ((d:Int)-y)
  plus : ∀ x y, 0≤x → 0≤y → P x → P y → P (x+y)

variable {P : Int → Prop}

/-- A value is either already present, or the interval obtained by
adding the possible range of later contributions is present at each
later requested success, subject to the indicated distance condition. -/
def Safe (P : Int → Prop) (C : Set Int) (d : Nat) (X : Set Nat) (h : Nat) (x : Int) :=
  0≤x ∧ x≤(↑(h*d):Int) ∧ P ((↑(h*d):Int)-x) ∧ (x∈Sums C h ∨
    ∀ k∈X, h≤k → ∀ y : Int, x≤y → (↑(h*d):Int)-x≤(↑(k*d):Int)-y →
      P ((↑(k*d):Int)-y) → y∈Sums C k)

theorem Deficits.sums (c : Deficits C d P) (l : C⊆Set.Icc (0:Int) d) (s : x∈Sums C h) :
    P ((↑(h*d):Int)-x) := by
  induction h generalizing x with
  | zero =>
    rw [sum_zero.mp s,Nat.zero_mul,Nat.cast_zero,sub_zero]
    exact c.zero
  | succ h ih =>
    obtain ⟨y,g,z,t,rfl⟩ := sum_succ.mp s
    have a := (l g).2
    have b := (interval_bound (sum_mono t l)).2
    have e := c.plus _ _ (by omega) (by omega) (c.letter _ g) (ih t)
    rw [Nat.succ_mul]
    convert e using 1
    omega

theorem Safe.usual (c : Deficits C d P) (l : C⊆Set.Icc (0:Int) d) (s : x∈Sums C h) :
    Safe P C d X h x :=
  ⟨(interval_bound (sum_mono s l)).1,(interval_bound (sum_mono s l)).2,c.sums l s,.inl s⟩

theorem Safe.plus {k : Nat} {y : Int} (p : Safe P C d X h x) (q : Safe P C d X k y)
    (D : Deficits C d P) : Safe P C d X (h+k) (x+y) := by
  obtain ⟨a,b,d₁,e⟩ := p
  obtain ⟨c,f,d₂,g⟩ := q
  refine ⟨by omega,by rw [Nat.add_mul]; omega,?_,?_⟩
  · have w := D.plus _ _ (by omega) (by omega) d₁ d₂
    rw [Nat.add_mul]
    convert w using 1
    omega
  rcases e with m|m
  · rcases g with n|n
    · exact .inl (sum_add m n)
    refine .inr (fun j t l z i v => n j t (by omega) z (by omega) ?_)
    rw [Nat.add_mul] at v
    omega
  refine .inr (fun j t l z i v => m j t (by omega) z (by omega) ?_)
  rw [Nat.add_mul] at v
  omega

theorem Safe.rows (c : Deficits C d P) (l : C⊆Set.Icc (0:Int) d)
    (v : ∀ i, 1<i → i∉X → Below X i → Safe P C d X i (w i))
    (p : Gen (Requests C X w) 0 {0} h x) (u : Below X h) : Safe P C d X h x := by
  induction p with
  | zero => exact Safe.usual c l (sums_zero C)
  | @given i z a =>
    rcases a with ⟨rfl,g⟩|⟨b,r,rfl⟩
    · exact Safe.usual c l (sum_one.mpr g)
    exact v i b r u
  | scalar a => exact Safe.usual c l (sum_zero.mpr a)
  | add _ _ ih jh => exact (ih (u.down (by omega))).plus (jh (u.down (by omega))) c

theorem select (p : 0<m) (e : X∈Patterns m b r t) (h : Nat) :
    ∃ y : Int, 1<h → h∉X → y∉Sums (Ladder m b r t) h ∧
      (Below X h → Safe (fun _ => True) (Ladder m b r t) (width m b r t) X h y) := by
  classical
  by_cases n : 1<h ∧ h∉X ∧ Below X h
  · obtain ⟨u,v,g⟩ := n
    obtain ⟨i,a,s,o⟩ := e.2.2 h (Nat.find g) u (Nat.find_spec g).2 v (Nat.find_spec g).1
    have bnd : i*m+(m-1)≤h*width m b r t := by
      have j := Nat.mul_le_mul_right m a
      rw [Nat.succ_mul] at j
      rw [width_mul]
      omega
    refine ⟨(↑(i*m+(m-1)):Int),fun _ _ => ⟨ladder_gap (by omega) (by omega) b,
      fun _ => ⟨by omega,by omega,trivial,.inr ?_⟩⟩⟩
    intro k l hk y w z _
    have q := Nat.mul_le_mul_right r (Nat.find_min' g (show k∈X ∧ h≤k from ⟨l,hk⟩))
    exact ladder_full (i:=i) p (by omega) (by omega) (by omega)
  refine ⟨-1,fun u v => ⟨?_,fun b => False.elim (n ⟨u,v,b⟩)⟩⟩
  intro w
  have := interval_bound (sum_mono w (ladder_interval m b r t))
  omega

theorem sufficient_safe (c : Deficits C d P) (l : C⊆Set.Icc (0:Int) d) (z : 0∉X) (o : 1∈X)
    (choose : ∀ h, ∃ y : Int, 1<h → h∉X → y∉Sums C h ∧
      (Below X h → Safe P C d X h y)) :
    ∃ L : Nat → Set Int, Strict L ∧ (⋂ q, L q)=C ∧ SumSpectrum L=X := by
  let w := fun h => (choose h).choose
  have g : Choice C X w :=
    ⟨z,o,fun i a u => ((choose i).choose_spec a u).1⟩
  have d₀ : Fits 0 (Requests C X w) {0} := by
    refine ⟨?_,?_⟩
    · rintro _ rfl
      exact ⟨0,nsmul_zero _⟩
    intro i y _
    rw [zero_nsmul]
    exact pad_zero (show (0:Int)∈({0}:Set Int) from rfl) (sums_zero _) (Nat.zero_le _)
  have f := (Set.finite_Icc _ _).subset l
  obtain ⟨L,s,a⟩ := attain_chain (modulus_zero (AddMonoidHom.id Int) 1 Int.one_pos)
    (requests_input f X w) d₀ ⟨0,rfl⟩
  refine ⟨L,s,restored g (fun i => by rw [a]; exact fun _ v => Gen.given v) ?_⟩
  rw [a]
  intro k v y a₁
  have e₁ := Safe.rows (w:=w) (X:=X) c l
    (fun i j u => ((choose i).choose_spec j u).2) a₁ ⟨k,v,le_rfl⟩
  exact e₁.2.2.2.elim id (fun b => b k v le_rfl y le_rfl le_rfl e₁.2.2.1)

theorem sufficient (p : 0<m) (e : X∈Patterns m b r t) :
    ∃ L : Nat → Set Int, Strict L ∧ (⋂ q, L q)=Ladder m b r t ∧ SumSpectrum L=X :=
  sufficient_safe (P:=fun _ => True) ⟨trivial,fun _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
    (ladder_interval m b r t) e.1 e.2.1 (select p e)

/-- Both original problems reduce to explicit arithmetic implications,
even for one-point first intervals or overlapping intervals. -/
theorem ladder_rule (Q : Type v) [Infinite Q] (p : 0<m) (b r t : Nat) :
    SumH Q (Ladder m b r t)=Patterns m b r t ∧
    SumHstar (Ladder m b r t)=Patterns m b r t := by
  have f := (Set.finite_Icc _ _).subset (ladder_interval m b r t)
  have w : Patterns m b r t ⊆ SumHstar (Ladder m b r t) := by
    intro X s
    obtain ⟨L,g,c,l⟩ := sufficient p s
    exact ⟨L,as_chain g,c,l⟩
  constructor
  · refine Set.Subset.antisymm ?_ (fun _ a => sums_two.mpr (Compression.indexed_of_chain f
      (infinite_iff.mpr inferInstance) (sums_six.mp (w a))))
    rintro _ ⟨A,_,c,rfl⟩
    exact necessary p c
  refine Set.Subset.antisymm ?_ w
  rintro _ ⟨A,_,c,rfl⟩
  exact necessary p c

/-- Each absent implication is witnessed by an actual spectrum having
just one consecutive interval of failures. -/
theorem opens_iff (p : 0<m) (b r t : Nat) (u : 1<h) (l : h≤k) :
    Opens m b r t h k ↔ ∃ X∈SumHstar (Ladder m b r t), h∉X ∧ k∈X := by
  rw [(ladder_rule Nat p b r t).2]
  refine ⟨?_,fun ⟨_,e,x,y⟩ => e.2.2 h k u l x y⟩
  rintro ⟨i,a,s,z⟩
  let X := {j : Nat | 0<j ∧ (j<h ∨ m≤j*r+i*t+1)}
  refine ⟨X,⟨fun g => Nat.lt_irrefl _ g.1,⟨by omega,.inl u⟩,?_⟩,
    fun g => g.2.elim (Nat.lt_irrefl h) s.not_ge,⟨by omega,.inr z⟩⟩
  intro j v q e f w
  have jh : h≤j := le_of_not_gt fun c => f ⟨by omega,.inl c⟩
  exact ⟨i,lt_of_lt_of_le a (Nat.mul_le_mul_right b jh),
    lt_of_not_ge fun c => f ⟨by omega,.inr c⟩,w.2.resolve_left (by omega)⟩

/-- Each spectrum is a nonempty lower set of the indicated order on
the positive integers. -/
def Required (m b r t h k : Nat) := h≤k ∧ (h≤1 ∨ ¬ Opens m b r t h k)

theorem patterns_iff :
    X∈Patterns m b r t ↔ 0∉X ∧ 1∈X ∧
      ∀ h k, 0<h → Required m b r t h k → k∈X → h∈X := by
  constructor
  · rintro ⟨s,g,w⟩
    refine ⟨s,g,?_⟩
    rintro h k l ⟨p,u|u⟩ v
    · rwa [show h=1 by omega]
    by_contra x
    have : h≠1 := fun e => x (e.symm ▸ g)
    exact u (w h k (by omega) p x v)
  rintro ⟨s,g,w⟩
  exact ⟨s,g,fun i j a c l v => Classical.byContradiction fun f =>
    l (w i j (by omega) ⟨c,.inr f⟩ v)⟩

theorem Required.refl (m b r t i : Nat) : Required m b r t i i :=
  ⟨le_rfl,.inr (fun ⟨_,_,g,u⟩ => g.not_ge u)⟩

theorem Required.trans (p : Required m b r t h i) (q : Required m b r t i j) :
    Required m b r t h j := by
  refine ⟨p.1.trans q.1,?_⟩
  by_cases g : h≤1
  · exact .inl g
  refine .inr ?_
  rintro ⟨n,v,s,l⟩
  have w := p.1
  have b₁ : n<i*b := v.trans_le (Nat.mul_le_mul_right b w)
  rcases lt_or_ge (i*r+n*t+1) m with u|u
  · exact q.2.resolve_left (by omega) ⟨n,b₁,u,l⟩
  exact p.2.resolve_left g ⟨n,v,s,u⟩

theorem Required.antisymm (p : Required m b r t h i) (q : Required m b r t i h) :
    h=i := le_antisymm p.1 q.1

theorem union_closed {P : Set (Set Nat)} (a : P.Nonempty) (p : P ⊆ Patterns m b r t) :
    ⋃₀ P ∈ Patterns m b r t := by
  obtain ⟨X,v⟩ := a
  refine patterns_iff.mpr ⟨fun ⟨Y,w,t⟩ => (p w).1 t,⟨X,v,(p v).2.1⟩,?_⟩
  rintro i j h u ⟨Y,w,s⟩
  exact ⟨Y,w,(patterns_iff.mp (p w)).2.2 i j h u s⟩

theorem inter_closed {P : Set (Set Nat)} (a : P.Nonempty) (p : P ⊆ Patterns m b r t) :
    ⋂₀ P ∈ Patterns m b r t := by
  obtain ⟨X,v⟩ := a
  refine patterns_iff.mpr ⟨fun w => (p v).1 (w X v),fun _ w => (p w).2.1,?_⟩
  exact fun i j h u s Y w => (patterns_iff.mp (p w)).2.2 i j h u (s Y w)

/-- Every two-interval set [0,r] ∪ [m,m+r+t] occurs with b=1. -/
theorem two_intervals (m r t : Nat) :
    Ladder m 1 r t = Set.Icc (0:Int) r ∪ Set.Icc (m:Int) (↑(m+r+t):Int) := by
  ext y
  constructor
  · rintro ⟨i,z,p,q,rfl⟩
    rcases show i=0 ∨ i=1 by omega with g|g
    · subst i
      simp only [Nat.zero_mul] at q ⊢
      exact .inl ⟨by omega,by omega⟩
    subst i
    simp only [Nat.one_mul] at q ⊢
    exact .inr ⟨by omega,by omega⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨0,y.toNat,by omega,by omega,by rw [Nat.zero_mul]; omega⟩
  exact ⟨1,y.toNat-m,le_rfl,by rw [Nat.one_mul]; omega,by rw [Nat.one_mul]; omega⟩

theorem core_ladder (pd : a+2≤d) :
    (core a d : Set Int)=Ladder (a+1) 1 1 (d-a-2) := by
  rw [two_intervals]
  ext y
  simp only [Finset.mem_coe,mem_core,Set.mem_union,Set.mem_Icc]
  omega

theorem core_rule (Q : Type v) [Infinite Q] (pd : a+2≤d) :
    SumH Q (core a d : Set Int)=Patterns (a+1) 1 1 (d-a-2) ∧
    SumHstar (core a d : Set Int)=Patterns (a+1) 1 1 (d-a-2) := by
  rw [core_ladder pd]
  exact ladder_rule Q (Nat.succ_pos _) _ _ _

/-- First h≥2 where the length-hr intervals touch their neighbors.
Used for m,r>0. -/
def transition (m r : Nat) := max 2 ((m-2)/r+1)

theorem transition_iff (u : 0<r) (l : 2≤h) :
    transition m r ≤ h ↔ m≤h*r+1 := by
  rw [transition,max_le_iff,and_iff_right l,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul u]
  have w := Nat.mul_pos (by omega : 0<h) u
  omega

theorem rectangular_patterns (g : 0<b) (u : 0<r) (m : Nat) :
    Patterns m b r 0 = Divided (transition m r) := by
  ext X
  constructor
  · rintro ⟨s,v,t⟩
    refine ⟨s,v,?_,?_⟩
    · intro i j l p w z
      by_contra a
      have e : i≠1 := fun q => a (q.symm ▸ v)
      obtain ⟨y,_,_,k⟩ := t i j (by omega) p a z
      rw [Nat.mul_zero,Nat.add_zero] at k
      exact w.not_ge ((transition_iff u (by omega)).mpr k)
    intro i j l p z
    by_contra a
    have y : 2≤i := (le_max_left _ _).trans l
    obtain ⟨x,_,w,_⟩ := t i j y p a z
    rw [Nat.mul_zero,Nat.add_zero] at w
    exact w.not_ge ((transition_iff u y).mp l)
  rintro ⟨s,v,t,w⟩
  refine ⟨s,v,?_⟩
  intro i j l p a z
  have y : i<transition m r := lt_of_not_ge fun q => a (w i j q p z)
  have x : transition m r≤j := le_of_not_gt fun q => a (t i j l.le p q z)
  refine ⟨0,Nat.mul_pos (by omega) g,?_,?_⟩
  · rw [Nat.zero_mul,Nat.add_zero]
    exact lt_of_not_ge fun c => y.not_ge ((transition_iff u l).mpr c)
  rw [Nat.zero_mul,Nat.add_zero]
  exact (transition_iff u (l.trans_le p)).mp x

theorem rectangular (Q : Type v) [Infinite Q] (p : 0<m) (g : 0<b) (u : 0<r) :
    SumH Q (Ladder m b r 0)=Divided (transition m r) ∧
    SumHstar (Ladder m b r 0)=Divided (transition m r) := by
  rw [← rectangular_patterns g u m]
  exact ladder_rule Q p _ _ _

/-- For C = {0,1,a+1,a+2}, choose initial segments independently in
[1,a-1] and in [a,∞).  The first must contain 1. -/
theorem four (Q : Type v) [Infinite Q] (p : 2≤a) :
    SumH Q (core a (a+2) : Set Int)=Divided a ∧
    SumHstar (core a (a+2) : Set Int)=Divided a := by
  have q := rectangular Q (Nat.succ_pos a) Nat.one_pos Nat.one_pos
  have h : transition (a+1) 1=a := by rw [transition,Nat.div_one]; omega
  rw [h] at q
  rwa [core_ladder (le_refl (a+2)),show a+2-a-2=0 by omega]

/-! ## Translation, reflection and the complete two-interval formula -/
section
variable {G : Type u} [AddCommGroup G] {Q : Type v} {A : Q → Set G}
  {B : Set G}

theorem flip_flip (z : G) (B : Set G) : Flip z (Flip z B)=B := by
  ext y
  simp [Flip]

theorem flip_inter (z : G) (s : (⋂ i, A i)=B) :
    (⋂ i, Flip z (A i))=Flip z B := by
  rw [←s]
  ext y
  simp [Flip]

theorem flip_spectrum (z : G) (A : Q → Set G) :
    SumSpectrum (fun i => Flip z (A i))=SumSpectrum A := by
  ext j
  rw [spectrum_iff (flip_inter z (A:=A) rfl),spectrum_iff (A:=A) rfl]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro r y a
    exact (reverse_iff z).mp (r fun i => reversed z (a i))
  intro r y a
  have t := reversed z (r (a:=j • z-y) (fun i => by
    have := reversed z (a i)
    rwa [flip_flip] at this))
  rwa [sub_sub_cancel] at t

theorem flip_lower (Q : Type v) (z : G) (B : Set G) :
    SumH Q B ⊆ SumH Q (Flip z B) ∧ SumHstar B ⊆ SumHstar (Flip z B) := by
  constructor
  · rintro _ ⟨A,s,c,rfl⟩
    refine ⟨fun i => Flip z (A i),?_,flip_inter z c,flip_spectrum z A⟩
    intro f
    apply s
    refine (f.image (Flip z)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,flip_flip z (A i)⟩
  rintro _ ⟨A,s,c,rfl⟩
  refine ⟨fun i => Flip z (A i),⟨fun i _ a => s.1 i a,?_⟩,flip_inter z c,flip_spectrum z A⟩
  refine s.2.mono ?_
  intro i w g
  have u := congrArg (Flip z) (show Flip z (A (i+1))=Flip z (A i) from g)
  rw [flip_flip,flip_flip] at u
  exact w u

theorem reflected (Q : Type v) (z : G) (B : Set G) :
    SumH Q (Flip z B)=SumH Q B ∧ SumHstar (Flip z B)=SumHstar B := by
  obtain ⟨u,v⟩ := flip_lower Q z B
  obtain ⟨m,g⟩ := flip_lower Q z (Flip z B)
  rw [flip_flip] at m g
  exact ⟨Set.Subset.antisymm m u,Set.Subset.antisymm g v⟩

theorem translated (Q : Type v) (z : G) (B : Set G) :
    SumH Q (Shift B z)=SumH Q B ∧ SumHstar (Shift B z)=SumHstar B := by
  have t : Shift B z = Flip z (Flip 0 B) := by
    ext y
    simp [Shift,Flip]
  rw [t]
  obtain ⟨u,v⟩ := reflected Q z (Flip 0 B)
  obtain ⟨m,g⟩ := reflected Q 0 B
  exact ⟨u.trans m,v.trans g⟩

end

theorem small (Q : Type v) [Infinite Q] (A : Finset Int) (g : A.Nonempty) (c : A.card≤3) :
    SumH Q (A : Set Int)=Segments ∧ SumHstar (A : Set Int)=Segments := by
  let a := A.min' g
  let b := A.max' g
  let B := A.image (fun z => z-a)
  have w : (B:Set Int) = Shift (A:Set Int) (-a) := by
    ext z
    change z∈A.image _ ↔ z- -a∈A
    rw [Finset.mem_image]
    exact ⟨fun ⟨y,v,e⟩ => (show y=z- -a by omega) ▸ v,fun e => ⟨_,e,by omega⟩⟩
  have z : 0∈B := Finset.mem_image.mpr ⟨a,A.min'_mem g,sub_self _⟩
  have t : b-a∈B := Finset.mem_image.mpr ⟨b,A.max'_mem g,rfl⟩
  have h : ∀ y∈B, 0≤y ∧ y≤b-a := by
    intro y p
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp p
    have i : a≤x := A.min'_le x u
    have j : x≤b := A.le_max' x u
    omega
  have e := three_rule Q z t h (Finset.card_image_le.trans c)
  obtain ⟨i,j⟩ := translated Q (-a) (A:Set Int)
  rwa [w,i,j] at e

/-- Closed formula for every union of two disjoint integer intervals,
including degenerate intervals with one point.  Use the shorter interval
first, reflecting if necessary. -/
theorem intervals (Q : Type v) [Infinite Q] {a b c d : Int}
    (p : a≤b) (u : b<c) (g : c≤d) :
    let C := Set.Icc a b ∪ Set.Icc c d
    let r := min (b-a).toNat (d-c).toNat
    let t := max (b-a).toNat (d-c).toNat-r
    let m := r+(c-b).toNat
    SumH Q C=Patterns m 1 r t ∧ SumHstar C=Patterns m 1 r t := by
  intro C r t m
  have full := ladder_rule Q (by unfold m; omega : 0<m) 1 r t
  by_cases k : b-a≤d-c
  · have s : Ladder m 1 r t = Shift C (-a) := by
      rw [two_intervals]
      ext y
      simp only [Set.mem_union,Set.mem_Icc,Shift,C,Set.mem_ofPred_eq]
      unfold m t r
      omega
    obtain ⟨i,j⟩ := translated Q (-a) C
    rwa [s,i,j] at full
  have s : Ladder m 1 r t = Flip d C := by
    rw [two_intervals]
    ext y
    simp only [Set.mem_union,Set.mem_Icc,Flip,C,Set.mem_ofPred_eq]
    unfold m t r
    omega
  obtain ⟨i,j⟩ := reflected Q d C
  rwa [s,i,j] at full

/-! ## Arbitrarily many independent failures with only four elements -/

def sparse (m : Nat) : Finset Int := {0,1,(m:Int),(m:Int)+2}

theorem sparse_card (p : 2≤m) : (sparse m).card=4 := by
  have e : (0:Int)∉({1,(m:Int),(m:Int)+2}:Finset Int) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have w : ({1,(m:Int),(m:Int)+2}:Finset Int).card=3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨by omega,by omega,by omega⟩
  rw [sparse,Finset.card_insert_of_notMem e,w]

theorem sparse_ladder (m : Nat) : (sparse m:Set Int) ⊆ Ladder m 1 1 1 := by
  rw [two_intervals]
  intro z
  simp only [sparse,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,
    Set.mem_union,Set.mem_Icc]
  omega

theorem sparse_interval (m : Nat) : (sparse m:Set Int) ⊆ Set.Icc (0:Int) (↑(m+2):Int) := by
  intro z
  simp only [sparse,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,Set.mem_Icc]
  omega

theorem sparse_dense (m : Nat) (q : i<h) (p : j≤h+i) :
    (↑(i*m+j):Int)∈Sums (sparse m:Set Int) h := by
  have o : 0∈(sparse m:Set Int) := by simp [sparse]
  have a : 1∈(sparse m:Set Int) := by simp [sparse]
  have b : (m:Int)∈(sparse m:Set Int) := by simp [sparse]
  have c : (m:Int)+2∈(sparse m:Set Int) := by simp [sparse]
  let v := min i (j/2)
  let s := j-2*v
  have l : v+(i-v)+s≤h := by unfold s v; omega
  have e := pad_zero o (sum_add (sum_add (sum_repeat v c) (sum_repeat (i-v) b))
    (sum_repeat s a)) l
  have t : v*m+(i-v)*m=i*m := by rw [←Nat.add_mul,show v+(i-v)=i by unfold v; omega]
  have u : 2*v+s=j := by unfold s v; omega
  rw [nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_add,mul_one,
    ← Nat.cast_mul,← Nat.cast_mul] at e
  convert e using 1
  omega

theorem sparse_fill (p : 0<m) (u : 1≤k) (a : m≤k+i+1) (s : (↑(i*m):Int)≤x)
    (l : x≤(↑((k-1)*m+(k+(k-1))):Int)) : x∈Sums (sparse m:Set Int) k := by
  have w : x∈Sums (Ladder m (k-1) k 1) 1 := by
    refine ladder_full (i:=i) p (by omega) s ?_
    rwa [Nat.one_mul,width,Nat.mul_one]
  obtain ⟨j,y,b,g,rfl⟩ := sum_one.mp w
  exact sparse_dense m (by omega) (by omega)

theorem sparse_drop (p : 0<m) (u : x∈Sums (sparse m:Set Int) (h+1))
    (l : (↑((h+1)*m):Int)<x) : x-((m:Int)+2)∈Sums (sparse m:Set Int) h := by
  induction h generalizing x with
  | zero =>
    have e := sum_one.mp u
    simp only [sparse,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at e
    rw [sum_zero]
    omega
  | succ h ih =>
    obtain ⟨y,g,z,b,rfl⟩ := sum_succ.mp u
    by_cases q : y=(m:Int)+2
    · rwa [q,add_comm ((m:Int)+2),add_sub_cancel_right]
    have a : y≤m := by
      simp only [sparse,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at g
      omega
    rw [Nat.succ_mul (h+1)] at l
    exact sum_succ.mpr ⟨y,g,_,ih b (by omega),by omega⟩

theorem sparse_descent (p : 0<m) (u : x+(k:Nat) • ((m:Int)+2)∈Sums (sparse m:Set Int) (h+k))
    (l : (↑(h*m):Int)≤x) : x∈Sums (sparse m:Set Int) h := by
  induction k with
  | zero => rwa [zero_nsmul,add_zero x] at u
  | succ k ih =>
    have a : (↑((h+k+1)*m):Int)<x+(k+1:Nat) • ((m:Int)+2) := by
      rw [nsmul_eq_mul,mul_add,←Nat.cast_mul,Nat.add_assoc, Nat.add_mul]
      omega
    have g := sparse_drop p u a
    rw [succ_nsmul,←add_assoc,add_sub_cancel_right] at g
    exact ih g

def Permitted (m : Nat) (z : Int) := (m:Int)<z ∨ z%2=0

theorem sparse_deficits (m : Nat) :
    Deficits (sparse m:Set Int) (m+2) (Permitted m) := by
  refine ⟨.inr rfl,?_,?_⟩
  · intro y t
    simp only [sparse,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at t
    unfold Permitted
    omega
  intro y z u v g b
  unfold Permitted at *
  omega

theorem sparse_recover (p : 0<m) (l : h≤k) (u : x∉Sums (sparse m:Set Int) h)
    (g : ∀ c∈Sums (sparse m:Set Int) (k-h), x+c∈Sums (sparse m:Set Int) k) :
    h+2≤m ∧ m≤k+h ∧ (m=2*h+1 → h+1<k) := by
  have d : (m:Int)+2∈(sparse m:Set Int) := by simp [sparse]
  have a : x<(↑(h*m):Int) := by
    by_contra e
    have w := g _ (sum_repeat (k-h) d)
    exact u (sparse_descent p (by rw [Nat.add_sub_of_le l]; exact w) (le_of_not_gt e))
  have o : 0∈(sparse m:Set Int) := by simp [sparse]
  have c : 1∈(sparse m:Set Int) := by simp [sparse]
  have b := interval_bound (sum_mono (g 0 (pad_zero o (sums_zero _) (Nat.zero_le _)))
    (sparse_interval m))
  let i := x.toNat/m
  let j := x.toNat%m
  have w : i<h := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have v : j<m := Nat.mod_lt _ p
  have e : x=(↑(i*m+j):Int) := by
    have t := Nat.mod_add_div x.toNat m
    rw [Nat.mul_comm m] at t
    unfold i j
    omega
  have q : h+i<j := lt_of_not_ge fun s => u (e.symm ▸ sparse_dense m w s)
  have : h<j := lt_of_le_of_lt (Nat.le_add_right h i) q
  have next : k+i+1≥m := by
    by_contra t
    let z := k+i+1-j
    have s : (z:Int)∈Sums (sparse m:Set Int) (k-h) := by
      have f := pad_zero o (sum_repeat z c) (show z≤k-h by unfold z; omega)
      rwa [nsmul_eq_mul,mul_one] at f
    have r := sum_mono (g _ s) (sparse_ladder m)
    rw [e,←Nat.cast_add,Nat.add_assoc] at r
    exact ladder_gap (i:=i) (h:=k) (t:=1) (r:=1) (s:=j+z) (by unfold z; omega)
      (by unfold z; omega) 1 r
  refine ⟨by omega,by omega,?_⟩
  intro odd
  by_contra bad
  have eq : h+1=k := by omega
  have i₁ : i+1=h := by omega
  have q₁ : j+1=m := by omega
  have r := g _ (sum_repeat (k-h) d)
  rw [show k-h=1 by omega,one_nsmul] at r
  have z := (sparse_deficits m).sums (sparse_interval m) r
  have prod : k*m=i*m+2*m := by rw [←Nat.add_mul,show i+2=k by omega]
  unfold Permitted at z
  rw [Nat.mul_add] at z
  omega

theorem sparse_endpoint {δ : Nat} (even : δ%2=0) (s : δ≤2*k) :
    (↑(k*(m+2)):Int)-δ∈Sums (sparse m:Set Int) k := by
  let j := δ/2
  have a : (m:Int)∈(sparse m:Set Int) := by simp [sparse]
  have b : (m:Int)+2∈(sparse m:Set Int) := by simp [sparse]
  have u : j+(k-j)=k := by unfold j; omega
  have t := sum_add (sum_repeat j a) (sum_repeat (k-j) b)
  rw [u,nsmul_eq_mul,nsmul_eq_mul,mul_add,←Nat.cast_mul,←Nat.cast_mul] at t
  have w : j*m+(k-j)*m=k*m := by rw [←Nat.add_mul,u]
  convert t using 1
  rw [Nat.mul_add]
  unfold j at *
  omega

def SparsePatterns (m : Nat) : Set (Set Nat) :=
  {X | 0∉X ∧ 1∈X ∧ ∀ h k, 1<h → h≤k → h∉X → k∈X → h+2≤m ∧ m≤k+h ∧ (m=2*h+1 → h+1<k)}

theorem sparse_necessary {Q : Type v} {A : Q → Set Int} (p : 0<m)
    (c : (⋂ q,A q)=(sparse m:Set Int)) : SumSpectrum A ∈ SparsePatterns m := by
  have f := (required c rfl).choose_spec
  refine ⟨f.1.zero,f.1.one,?_⟩
  intro h k q u a j
  refine sparse_recover p u (f.1.outside h q a) ?_
  have w := f.2.1 h (.inr ⟨q,a,rfl⟩)
  intro y v
  refine f.2.2 k j (fun i => ?_)
  have s := sum_add (w i) (sum_mono v (fun _ e => Set.mem_iInter.mp (c.symm ▸ e) i))
  rwa [Nat.add_sub_of_le u] at s

theorem sparse_witness (u : 1<h) (v : h∉X) (a : h+2≤m)
    (s : ∀ k∈X, h≤k → m≤k+h ∧ (m=2*h+1 → h+1<k)) :
    ∃ y : Int, y∉Sums (sparse m:Set Int) h ∧
      Safe (Permitted m) (sparse m:Set Int) (m+2) X h y := by
  let i := if 2*h+1<m then h-1 else min (h-2) (m-h-2)
  let j := if 2*h+1<m then m-2 else m-1
  let z := i*m+j
  have gap₁ : h*1+i*1<j := by unfold i j; split <;> omega
  have gap₂ : j<m := by unfold j; split <;> omega
  have ok : z≤h*(m+2) ∧ Permitted m ((↑(h*(m+2)):Int)-(z:Int)) := by
    unfold z i j Permitted
    rw [Nat.mul_add]
    split
    · rw [Nat.sub_mul,Nat.one_mul]
      have := Nat.le_mul_of_pos_left m (by omega : 0<h)
      omega
    have g : min (h-2) (m-h-2)+2≤h := by omega
    have e := Nat.mul_le_mul_right m g
    rw [Nat.add_mul] at e
    omega
  refine ⟨(z:Int),fun t => ladder_gap gap₁ gap₂ 1 (sum_mono t (sparse_ladder m)),
    by omega,by omega,ok.2,.inr ?_⟩
  intro k t e x l r w
  have hk : h≠k := fun q => v (q.symm ▸ t)
  obtain ⟨n,d⟩ := s k t e
  let δ := (↑(k*(m+2)):Int)-x
  have z₀ : 0≤δ := by unfold δ; omega
  by_cases c : δ≤m
  · have even : δ.toNat%2=0 := by change Permitted m δ at w; unfold Permitted at w; omega
    have low : δ.toNat≤2*k := by omega
    rw [show x=(↑(k*(m+2)):Int)-δ.toNat by unfold δ at *; omega]
    exact sparse_endpoint even low
  refine sparse_fill (i:=i) (by omega) (by omega) (by unfold i; split <;> omega)
    (by unfold z at l; omega) ?_
  rw [Nat.sub_mul,Nat.one_mul]
  unfold δ at c
  rw [Nat.mul_add k] at c
  omega

/-- The two inequalities give the full rule with one extra implication.
For odd m, success at order (m+1)/2 forces success at order (m-1)/2. -/
theorem sparse_rule (Q : Type v) [Infinite Q] (p : 0<m) :
    SumH Q (sparse m:Set Int)=SparsePatterns m ∧
    SumHstar (sparse m:Set Int)=SparsePatterns m := by
  have c : SparsePatterns m ⊆ SumHstar (sparse m:Set Int) := by
    intro X e
    have g : ∀ h, ∃ y : Int, 1<h → h∉X → y∉Sums (sparse m:Set Int) h ∧
        (Below X h → Safe (Permitted m) (sparse m:Set Int) (m+2) X h y) := by
      intro h
      by_cases v : 1<h ∧ h∉X ∧ Below X h
      · obtain ⟨j,w,k,r,q⟩ := v
        obtain ⟨y,f,l⟩ := sparse_witness j w (e.2.2 h k j q w r).1
          (fun i v t => (e.2.2 h i j t w v).2)
        exact ⟨y,fun _ _ => ⟨f,fun _ => l⟩⟩
      refine ⟨-1,fun i u => ⟨?_,fun b => False.elim (v ⟨i,u,b⟩)⟩⟩
      intro r
      have := interval_bound (sum_mono r (sparse_interval m))
      omega
    obtain ⟨L,s,r⟩ := sufficient_safe (sparse_deficits m) (sparse_interval m) e.1 e.2.1 g
    exact ⟨L,as_chain s,r⟩
  constructor
  · refine Set.Subset.antisymm ?_ (fun _ a => sums_two.mpr (Compression.indexed_of_chain
      (sparse m).finite_toSet (infinite_iff.mpr inferInstance) (sums_six.mp (c a))))
    rintro _ ⟨A,_,w,rfl⟩
    exact sparse_necessary p w
  refine Set.Subset.antisymm ?_ c
  rintro _ ⟨A,_,w,rfl⟩
  exact sparse_necessary p w

theorem dense_equiv (m : Nat) : SparsePatterns m=
    {X∈Patterns m 1 1 1 | ∀ h, m=2*h+1 → 1<h → h+1∈X → h∈X} := by
  ext X
  constructor
  · rintro ⟨z,o,c⟩
    refine ⟨⟨z,o,?_⟩,?_⟩
    · intro h k p l u v
      obtain ⟨a,b,_⟩ := c h k p l u v
      have e : h≠k := fun g => u (g.symm ▸ v)
      exact ⟨m-k-1,by omega,by omega,by omega⟩
    intro h a u t
    by_contra w
    exact Nat.lt_irrefl _ ((c h (h+1) u (by omega) w t).2.2 a)
  rintro ⟨⟨z,o,c⟩,w⟩
  refine ⟨z,o,?_⟩
  intro h k p l u v
  obtain ⟨i,a,b,d⟩ := c h k p l u v
  refine ⟨by omega,by omega,?_⟩
  intro g
  have e : h+1≠k := fun t => u (w h g p (t.symm ▸ v))
  have s : h≠k := fun t => u (t.symm ▸ v)
  omega

def suppress (F : Set Nat) : Set Nat := {h | 0<h ∧ h∉F}

/-- The largest block on which every failure choice is independent.
It is exactly [max(2,⌈m/2⌉), m-2] for the four-point family. -/
def FreeOrders (m : Nat) : Set Nat := {h | 1<h ∧ h+2≤m ∧ m≤2*h}

theorem flexible {J : Set Nat} (l : 0∉J) :
    (∀ F⊆J, suppress F∈SparsePatterns m) ↔ J⊆FreeOrders m := by
  constructor
  · intro t h s
    have w := t {h} (Set.singleton_subset_iff.mpr s)
    have o : h≠1 := fun g => w.2.1.2 g.symm
    have z : h≠0 := fun g => l (g ▸ s)
    have e : h∉suppress {h} := fun v => v.2 rfl
    have p : h+1∈suppress {h} := ⟨Nat.succ_pos _,fun a => Nat.succ_ne_self h a⟩
    obtain ⟨a,b,c⟩ := w.2.2 h (h+1) (by omega) (by omega) e p
    exact ⟨by omega,by omega,by omega⟩
  intro t F a
  have r : F⊆FreeOrders m := Set.Subset.trans a t
  refine ⟨fun v => Nat.lt_irrefl _ v.1,⟨Nat.one_pos,fun g => Nat.lt_irrefl _ (r g).1⟩,?_⟩
  intro h k v u w b
  have e : h≠k := fun q => w (q.symm ▸ b)
  obtain ⟨_,x,y⟩ := r (show h∈F from Classical.byContradiction fun g => w ⟨by omega,g⟩)
  exact ⟨x,by omega,by omega⟩

theorem maximal_block (Q : Type v) [Infinite Q] {n : Nat} (p : 0<n)
    {J : Set Nat} (l : 0∉J) :
    let B := (sparse (2*n+2):Set Int)
    ((∀ F⊆J, suppress F∈SumHstar B) ↔ J⊆Set.Icc (n+1) (2*n)) ∧
    ((∀ F⊆J, suppress F∈SumH Q B) ↔ J⊆Set.Icc (n+1) (2*n)) := by
  dsimp only
  obtain ⟨e,u⟩ := sparse_rule Q (m:=2*n+2) (by omega)
  have g : FreeOrders (2*n+2)=Set.Icc (n+1) (2*n) := by
    ext h
    change (1<h ∧ h+2≤2*n+2 ∧ 2*n+2≤2*h) ↔ n+1≤h ∧ h≤2*n
    omega
  rw [e,u,←g]
  exact ⟨flexible l,flexible l⟩

theorem free_block (Q : Type v) [Infinite Q] {n : Nat} (p : 0<n)
    {F : Set Nat} (a : F⊆Set.Icc (n+1) (2*n)) :
    let B := (sparse (2*n+2):Set Int)
    suppress F∈SumHstar B ∧ suppress F∈SumH Q B := by
  have l : 0∉Set.Icc (n+1) (2*n) := fun g => Nat.not_succ_le_zero _ g.1
  obtain ⟨u,w⟩ := maximal_block Q p l
  exact ⟨u.mpr Set.Subset.rfl F a,w.mpr Set.Subset.rfl F a⟩

theorem nonempty_of_single {Q : Type v} {A : Q → Set Int} (g : (⋂ q,A q)=C)
    (u : 1<h) (s : SumSpectrum A=suppress {h}) : C.Nonempty := by
  obtain ⟨w,_,r,c⟩ := required g s
  have a : h∉suppress {h} := fun v => v.2 rfl
  have b : h+h∈suppress {h} := ⟨by omega,fun v => by change h+h=h at v; omega⟩
  have t := r h (.inr ⟨u,a,rfl⟩)
  have f := c (h+h) b (fun i => sum_add (t i) (t i))
  by_contra e
  rw [Set.not_nonempty_iff_eq_empty.mp e] at f
  exact Exact.empty_sum (by omega) f

theorem single_not_segment (u : 1<h) : suppress {h}∉Segments := by
  intro p
  have g : h+1∈suppress {h} := ⟨by omega,fun v => by change h+1=h at v; omega⟩
  exact (p.2.2 h (h+1) (by omega) (by omega) g).2 rfl

/-- All choices of failures in [n+1,2n], with success everywhere else. -/
def Independent (P : Set (Set Nat)) (n : Nat) :=
  ∀ F⊆Set.Icc (n+1) (2*n), suppress F∈P

/-- Four is optimal in each question, even allowing the empty core in
the competing class and requiring only one independently failed order. -/
theorem minimum (Q : Type v) [Infinite Q] {n : Nat} (p : 0<n) :
    IsLeast {k | ∃ A : Finset Int, A.card=k ∧ Independent (SumH Q (A:Set Int)) n} 4 ∧
    IsLeast {k | ∃ A : Finset Int, A.card=k ∧ Independent (SumHstar (A:Set Int)) n} 4 := by
  have sub : ({n+1}:Set Nat)⊆Set.Icc (n+1) (2*n) := by
    rintro _ rfl
    exact ⟨le_rfl,by omega⟩
  have card := sparse_card (m:=2*n+2) (by omega)
  refine ⟨⟨⟨_,card,fun _ l => (free_block Q p l).2⟩,?_⟩,
    ⟨⟨_,card,fun _ l => (free_block Q p l).1⟩,?_⟩⟩
  · rintro k ⟨A,s,t⟩
    by_contra x
    have w := t _ sub
    obtain ⟨B,_,g,f⟩ := w
    obtain ⟨y,a⟩ := nonempty_of_single g (by omega) f
    have q := t _ sub
    rw [(small Q A ⟨y,a⟩ (by omega)).1] at q
    exact single_not_segment (by omega) q
  rintro k ⟨A,s,t⟩
  by_contra x
  have w := t _ sub
  obtain ⟨B,_,g,f⟩ := w
  obtain ⟨y,a⟩ := nonempty_of_single g (by omega) f
  have q := t _ sub
  rw [(small Q A ⟨y,a⟩ (by omega)).2] at q
  exact single_not_segment (by omega) q

#print axioms onset_eq
#print axioms cutoff_core
#print axioms isolated
#print axioms exact_chain
#print axioms sharp
#print axioms optimal
#print axioms sufficient_safe
#print axioms ladder_rule
#print axioms opens_iff
#print axioms patterns_iff
#print axioms Required.trans
#print axioms union_closed
#print axioms inter_closed
#print axioms core_rule
#print axioms rectangular
#print axioms four
#print axioms reflected
#print axioms translated
#print axioms small
#print axioms intervals
#print axioms sparse_dense
#print axioms sparse_witness
#print axioms sparse_rule
#print axioms dense_equiv
#print axioms maximal_block
#print axioms free_block
#print axioms minimum
end AbelianSpectra.Strip.Optimal
