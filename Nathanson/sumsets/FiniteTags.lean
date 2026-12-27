import BalancedPair
import ScalarFactor

/-!
# Simultaneous witnesses by cancellation of finitely many labels

At every failed order below a success put one cancelling pair into a
single auxiliary set. A second set is just NC. Up to order N the sums
common to the two sets are precisely the purely additive closure of the
requests. Only triangular independence of the labels is needed.
-/
set_option autoImplicit false
namespace AbelianSpectra.Auxiliary
open Scalar Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {x : G}
    {Y : Set Nat} {e i h d n N : Nat} {w b : Nat → G} {f : Nat → G →+ G}

def Miss (Y : Set Nat) (d : Nat) := 1<d ∧ Below Y d ∧ d∉Y

theorem Miss.lt (g : Miss Y d) (l : Y⊆upto N) : d<N := by
  obtain ⟨k,a,t⟩ := g.2.1
  exact lt_of_lt_of_le (lt_of_le_of_ne t (fun r => g.2.2 (r.symm ▸ a))) (l a)

structure Labels (C : Set G) (N : Nat) (b : Nat → G) (f : Nat → G →+ G) : Prop where
  core : ∀ d, 1<d → d<N → Kills (f d) C
  previous : ∀ i d, 1<i → i<d → d<N → f d (b i)=0
  unique : ∀ d, 1<d → d<N → ∀ i j : Nat, i+j≤N →
    i • f d (b d)=j • ((d-1) • f d (b d)) → i=j*(d-1)

def Tagged (C : Set G) (Y : Set Nat) (w b : Nat → G) (n : Nat) :=
  {y | y∈C ∨ ∃ d≤n, Miss Y d ∧ (y=b d ∨ y=w d-(d-1) • b d)}

theorem tagged_no (g : ¬Miss Y (n+1)) :
    Tagged C Y w b (n+1) = Tagged C Y w b n := by
  apply Set.Subset.antisymm
  · rintro _ (s|⟨d,t,r,q⟩)
    · exact .inl s
    have a : d≠n+1 := fun v => g (v ▸ r)
    exact .inr ⟨_,by omega,r,q⟩
  rintro _ (s|⟨d,t,r,q⟩)
  · exact .inl s
  exact .inr ⟨_,by omega,r,q⟩

theorem tagged_yes (g : Miss Y (n+1)) :
    Tagged C Y w b (n+1)=Block (Tagged C Y w b n) (n+1) (w (n+1)) (b (n+1)) := by
  apply Set.Subset.antisymm
  · rintro _ (s|⟨d,t,r,q⟩)
    · exact .inl (.inl s)
    by_cases p : d=n+1
    · subst d
      exact .inr q
    exact .inl (.inr ⟨d,by omega,r,q⟩)
  rintro _ ((s|⟨d,t,r,q⟩)|a)
  · exact .inl s
  · exact .inr ⟨d,by omega,r,q⟩
  exact .inr ⟨_,le_rfl,g,a⟩

theorem Labels.kills (s : Labels C N b f) (p : w∈Picks C Y N) (r : 1<d) (l : d<N)
    (a : n<d) : Kills (f d) (Tagged C Y w b n) := by
  rintro _ (u|⟨i,t,g,rfl|rfl⟩)
  · exact s.core d r l _ u
  · exact s.previous i d g.1 (by omega) l
  rw [map_sub,map_nsmul,(s.core d r l).sums (p.2.2.1 i),s.previous i d g.1 (by omega) l,
    nsmul_zero,sub_zero]

theorem Labels.peel (s : Labels C N b f) (p : w∈Picks C Y N) (r : Miss Y d) (l : d<N)
    (a : n<d) (t : h≤N) (u : x∈Sums (Block (Tagged C Y w b n) d (w d) (b d)) h)
    (k : f d x=0) : ∃ i j y, y∈Sums (Tagged C Y w b n) i ∧ i+d*j≤h ∧ x=y+j • w d := by
  refine peel_bounded ?_ (s.kills p r.1 l a) ((s.core d r.1 l).sums (p.2.2.1 d)) rfl u k
  intro i j q g
  have m := s.unique d r.1 l i j (q.trans t) g
  subst i
  refine ⟨by rw [Nat.mul_comm,mul_nsmul],j,?_,rfl⟩
  rw [Nat.mul_comm d,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.le_of_lt r.1)]

theorem repeated {U : Nat → Set G} (r : x∈U d) (j : Nat) : Gen U 0 ∅ (d*j) (j • x) := by
  induction j with
  | zero => rw [Nat.mul_zero,zero_nsmul]; exact .zero
  | succ j ih => rw [Nat.mul_succ,succ_nsmul]; exact .add ih (.given r)

theorem Labels.decode (s : Labels C N b f) (z : 0∈C) (p : w∈Picks C Y N)
    (l : Y⊆upto N) (t : h≤N) (g : x∈Sums (Tagged C Y w b n) h)
    (k : ∀ i, Miss Y i → f i x=0) : Gen (Seed C Y w) 0 ∅ h x := by
  induction n generalizing h x with
  | zero =>
    apply Gen.sums (seed_first p.2.1)
    apply sum_mono g
    rintro _ (u|⟨i,a,m,_⟩)
    · exact u
    have := m.1
    omega
  | succ n ih =>
    by_cases m : Miss Y (n+1)
    · rw [tagged_yes m] at g
      obtain ⟨i,j,y,a,q,rfl⟩ := s.peel p m (m.lt l) (Nat.lt_succ_self _) t g (k _ m)
      have r : ∀ d, Miss Y d → f d y=0 := by
        intro d v
        have u := k d v
        rw [map_add,map_nsmul,(s.core d v.1 (v.lt l)).sums (p.2.2.1 (n+1)),nsmul_zero,add_zero] at u
        exact u
      have v : w (n+1)∈Seed C Y w (n+1) := ⟨m.2.1,.inr ⟨m.1,m.2.2,rfl⟩⟩
      exact Gen.pad (Gen.add (ih (by omega) a r) (repeated v j)) (seed_first p.2.1 z) q
    rw [tagged_no m] at g
    exact ih t g k

def Pair (C : Set G) (Y : Set Nat) (w b : Nat → G) (N : Nat) : Bool → Set G
  | false => Tagged C Y w b N
  | true => Sums C N

theorem serve (z : 0∈C) (p : w∈Picks C Y N) (l : Y⊆upto N) (b : Nat → G) :
    Meets (Pair C Y w b N) (Seed C Y w) := by
  intro h x t j
  have o := pad_zero z (sums_zero _) (Nat.zero_le N)
  have n := l p.2.1
  cases j with
  | true =>
    rcases t.2 with ⟨rfl,r⟩|⟨u,_,rfl⟩
    · exact sum_one.mpr (pad_zero z (sum_one.mpr r) n)
    exact pad_zero o (sum_one.mpr (p.2.2.1 h)) u.le
  | false =>
    rcases t with ⟨v,⟨rfl,r⟩|⟨u,a,rfl⟩⟩
    · exact sum_one.mpr (.inl r)
    have m : Miss Y h := ⟨u,v,a⟩
    exact sum_mono (contains u.le C (w h) (b h)) (fun _ q =>
      q.imp_right (fun r => ⟨_,(m.lt l).le,m,r⟩))

theorem Labels.pair (s : Labels C N b f) (z : 0∈C) (p : w∈Picks C Y N)
    (l : Y⊆upto N) (t : h≤N) :
    Common (Pair C Y w b N) h=Scalar.Rows 0 (Seed C Y w) ∅ h := by
  refine Set.Subset.antisymm ?_ (Set.Subset.trans (pure_lower 0 _ h)
    (forced_lower _ (serve z p l b) h))
  intro x g
  apply s.decode z p l t (g false)
  intro d u
  have r : Kills (f d) (Sums C N) := fun _ a => (s.core d u.1 (u.lt l)).sums a
  exact r.sums (g true)

theorem Labels.forced (s : Labels C N b f) (e : Nat) (z : 0∈C) (p : w∈Picks C Y N)
    (l : Y⊆upto N) (t : h≤N) :
    Forced e (Seed C Y w) h=Scalar.Rows 0 (Seed C Y w) ∅ h := by
  refine Set.Subset.antisymm ?_ (pure_lower _ _ _)
  rw [←s.pair z p l t]
  exact forced_lower _ (serve z p l b) _

theorem Labels.indexed (s : Labels C N b f) (e : Nat) (z : 0∈C) (l : Y⊆upto N) :
    IndexTest C e N Y ↔ FreeTest C N Y := by
  refine ⟨to_free,?_⟩
  rintro ⟨w,p,g⟩
  refine ⟨_,p,?_⟩
  intro h a
  rw [s.forced e z p l (l a)]
  exact g h a

#print axioms Labels.decode
#print axioms Labels.pair
#print axioms Labels.forced
#print axioms Labels.indexed
end AbelianSpectra.Auxiliary
