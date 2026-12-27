import StripRankSharp

/-!
# Pair conditions above half the threshold

Let N be any cutoff. Among spectra in which a failure at h followed by
a success is possible only for 2h ≥ N, the complete classification
reduces to lower sets of a partial order. The test is simply whether
an x outside hC has x + (k-h)C contained in kC. Sums using two or more
extra points are already controlled by the cutoff.

The proof works in every infinite abelian group of modulus zero.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip.Upper
open Scalar Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {N i j h k : Nat}
    {x y : G} {X : Set Nat} {w : Nat → G}

def ExtendsTo (C : Set G) (i j : Nat) (x : G) : Prop :=
  ∀ y∈Sums C (j-i), x+y∈Sums C j

theorem ExtendsTo.raise (p : ExtendsTo C h i x) (u : h ≤ i) (a : i ≤ j) :
    ExtendsTo C h j x := by
  intro y v
  rw [show j-h=i-h+(j-i) by omega] at v
  obtain ⟨s,t,b,g,rfl⟩ := sum_parts v
  rw [←add_assoc]
  have r := sum_add (p s t) g
  rwa [Nat.add_sub_of_le a] at r

theorem ExtendsTo.push (p : ExtendsTo C h j x) (u : h ≤ i) (a : i ≤ j)
    (v : y∈Sums C (i-h)) : ExtendsTo C i j (x+y) := by
  intro z t
  rw [add_assoc]
  apply p
  have r := sum_add v t
  rwa [show i-h+(j-i)=j-h by omega] at r

theorem ExtendsTo.self (p : ExtendsTo C h h x) : x∈Sums C h := by
  have a := p 0 (by rw [Nat.sub_self]; exact sums_zero _)
  rwa [add_zero] at a

theorem ExtendsTo.recovers (p : ExtendsTo C h k x) (l : h≤k) : Recoverable C h x := by
  refine ⟨k-h,?_⟩
  rw [Nat.add_sub_of_le l]
  exact p

/-- All failures which have a later success are above the stated boundary. -/
def Late (N : Nat) (X : Set Nat) : Prop :=
  ∀ h k, 1<h → h≤k → h∉X → k∈X → N≤h+h

/-- The relation is restricted to positive integers when describing spectra. -/
def Required (C : Set G) (N h k : Nat) : Prop :=
  h≤k ∧ (h≤1 ∨ h+h<N ∨ ∀ x, ExtendsTo C h k x → x∈Sums C h)

def Lower (C : Set G) (N : Nat) (X : Set Nat) : Prop :=
  0∉X ∧ 1∈X ∧ ∀ h k, 0<h → Required C N h k → k∈X → h∈X

theorem Required.refl (C : Set G) (N h : Nat) : Required C N h h :=
  ⟨le_rfl,.inr (.inr (fun _ t => t.self))⟩

theorem Required.antisymm (a : Required C N h k) (b : Required C N k h) : h=k :=
  Nat.le_antisymm a.1 b.1

theorem Required.trans (a : Required C N h i) (b : Required C N i k) :
    Required C N h k := by
  obtain ⟨r,t⟩ := a
  obtain ⟨s,u⟩ := b
  refine ⟨r.trans s,?_⟩
  rcases t with t|t|t
  · exact .inl t
  · exact .inr (.inl t)
  rcases u with u|u|u
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  exact .inr (.inr (fun x p => t x (fun y v => u _ (p.push r s v))))

theorem Lower.pair (p : Lower C N X) (a : 1<h) (b : h≤k) (u : h∉X) (v : k∈X) :
    N≤h+h ∧ ∃ x∉Sums C h, ExtendsTo C h k x := by
  have z : ¬Required C N h k := fun t => u (p.2.2 h k (by omega) t v)
  refine ⟨Nat.le_of_not_gt (fun t => z ⟨b,.inr (.inl t)⟩),?_⟩
  by_contra r
  exact z ⟨b,.inr (.inr (fun x g => Classical.byContradiction
    (fun e => r ⟨x,e,g⟩)))⟩

theorem Lower.late (p : Lower C N X) : Late N X :=
  fun _ _ a b u v => (p.pair a b u v).1

theorem necessary {Q : Type v} {A : Q → Set G} (c : (⋂ q, A q)=C)
    (r : SumSpectrum A=X) (a : Late N X) : Lower C N X := by
  obtain ⟨w,p,t,s⟩ := required c r
  refine ⟨p.zero,p.one,?_⟩
  rintro h k l ⟨b,f⟩ v
  by_cases t₁ : h≤1
  · rw [show h=1 by omega]
    exact p.one
  by_contra u
  have g := a h k (by omega) b u v
  have d := (f.resolve_left t₁).resolve_left (Nat.not_lt_of_ge g)
  refine p.outside h (by omega) u (d (w h) ?_)
  have w₁ := t h (show w h∈Requests C X w h from .inr ⟨by omega,u,rfl⟩)
  intro y e
  refine s k v (fun q => ?_)
  have m := sum_add (w₁ q) (sum_mono e (fun _ z => Set.mem_iInter.mp (c.symm ▸ z) q))
  rwa [Nat.add_sub_of_le b] at m

def Safe (C : Set G) (N : Nat) (X : Set Nat) (h : Nat) (x : G) : Prop :=
  x∈Sums C h ∨ N≤h+h ∧ ∀ k∈X, h≤k → ExtendsTo C h k x

theorem Safe.add_core (p : Safe C N X h x) (q : y∈Sums C i) :
    Safe C N X (h+i) (x+y) := by
  rcases p with p|⟨a,b⟩
  · exact .inl (sum_add p q)
  refine .inr ⟨by omega,fun k v l => (b k v (by omega)).push (by omega) l ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem Safe.add (c : Cutoff C 0 N) (p : Safe C N X h x) (q : Safe C N X i y) :
    Safe C N X (h+i) (x+y) := by
  by_cases l : y∈Sums C i
  · exact p.add_core l
  by_cases f : x∈Sums C h
  · rw [Nat.add_comm h i,add_comm x y]
    exact q.add_core f
  obtain ⟨a,b⟩ := p.resolve_left f
  obtain ⟨u,v⟩ := q.resolve_left l
  refine .inr ⟨by omega,?_⟩
  intro k t r z e
  have f₁ := (b k t (by omega)).recovers (by omega)
  have f₂ := (v k t (by omega)).recovers (by omega)
  have s := sum_add ((f₁.add f₂).fill c (by omega)) e
  rwa [Nat.add_sub_of_le r] at s

theorem Safe.rows (c : Cutoff C 0 N)
    (v : ∀ h, 1<h → h∉X → Below X h → Safe C N X h (w h))
    (p : Gen (Requests C X w) 0 {0} h x) (u : Below X h) : Safe C N X h x := by
  induction p with
  | zero => exact .inl (sums_zero C)
  | @given i z a =>
    rcases a with ⟨rfl,g⟩|⟨b,r,rfl⟩
    · exact .inl (sum_one.mpr g)
    exact v i b r u
  | scalar a => exact .inl (sum_zero.mpr a)
  | add _ _ ih jh => exact Safe.add c (ih (u.down (by omega))) (jh (u.down (by omega)))

theorem select [Infinite G] (m : Modulus G 0) (f : C.Finite) (p : Lower C N X) (h : Nat) :
    ∃ x : G, 1<h → h∉X → x∉Sums C h ∧ (Below X h → Safe C N X h x) := by
  classical
  by_cases n : 1<h ∧ h∉X ∧ Below X h
  · obtain ⟨a,b,g⟩ := n
    obtain ⟨u,x,l,t⟩ := p.pair a (Nat.find_spec g).2 b (Nat.find_spec g).1
    refine ⟨x,fun _ _ => ⟨l,fun _ => .inr ⟨u,?_⟩⟩⟩
    intro k v s
    exact t.raise (Nat.find_spec g).2 (Nat.find_min' g (show k∈X ∧ h≤k from ⟨v,s⟩))
  obtain ⟨y,_,r⟩ := kernel_spare m f h
  exact ⟨y,fun a b => ⟨r,fun g => False.elim (n ⟨a,b,g⟩)⟩⟩

theorem strict [Infinite G] (m : Modulus G 0) (f : C.Finite) (c : Cutoff C 0 N)
    (p : Lower C N X) : ∃ L : Nat → Set G, Strict L ∧ (⋂ q, L q)=C ∧ SumSpectrum L=X := by
  let w := fun h => (select m f p h).choose
  have g : Choice C X w := ⟨p.1,p.2.1,fun i a u => ((select m f p i).choose_spec a u).1⟩
  have d : Fits 0 (Requests C X w) {0} := by
    refine ⟨?_,?_⟩
    · rintro _ rfl
      exact ⟨0,nsmul_zero _⟩
    intro i y _
    rw [zero_nsmul]
    exact pad_zero (show (0:G)∈({0}:Set G) from rfl) (sums_zero _) (Nat.zero_le _)
  obtain ⟨L,s,a⟩ := attain_chain m (requests_input f X w) d ⟨0,rfl⟩
  refine ⟨L,s,restored g (fun i => by rw [a]; exact fun _ v => Gen.given v) ?_⟩
  rw [a]
  intro k v y t
  have b : Safe C N X k y :=
    Safe.rows c (fun i j u => ((select m f p i).choose_spec j u).2) t ⟨k,v,le_rfl⟩
  exact b.elim id (fun l => (l.2 k v le_rfl).self)

theorem upper_rule [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G 0) (f : C.Finite) (c : Cutoff C 0 N) :
    (X∈SumH Q C ∧ Late N X ↔ Lower C N X) ∧
    (X∈SumHstar C ∧ Late N X ↔ Lower C N X) := by
  have a : Lower C N X → X∈SumHstar C := by
    intro p
    obtain ⟨L,s,r,t⟩ := strict m f c p
    exact ⟨L,as_chain s,r,t⟩
  constructor
  · refine ⟨?_,fun p => ⟨sums_two.mpr (Compression.indexed_of_chain f
      (infinite_iff.mpr inferInstance) (sums_six.mp (a p))),p.late⟩⟩
    rintro ⟨⟨A,_,t,r⟩,l⟩
    exact necessary t r l
  refine ⟨?_,fun p => ⟨a p,p.late⟩⟩
  rintro ⟨⟨A,_,t,r⟩,l⟩
  exact necessary t r l

#print axioms Required.trans
#print axioms strict
#print axioms upper_rule
end AbelianSpectra.Strip.Upper
