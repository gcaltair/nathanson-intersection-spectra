import PrescribedCore

/-!
# Exact realization of finite persistent sumsets

The first row may be empty. Unlike the nonempty-core construction, a
proof here has to account for the exact number of terms, without padding
the representation by zero. The criterion uses both the additive closure
of the rows and a finite scalar-image test.
-/

set_option autoImplicit false
namespace AbelianSpectra
namespace Exact
universe u v

section
variable {G : Type u} [AddCommGroup G]

structure Table (T : Nat → Set G) : Prop where
  finite : ∀ h, (T h).Finite
  base : ∀ x, x ∈ T 0 ↔ x = 0
  plus : ∀ i j x y, x ∈ T i → y ∈ T j → x+y ∈ T (i+j)

variable {T : Nat → Set G} {h k : Nat} {x : G} {F : Set G}

theorem Table.sums (t : Table T) (w : x ∈ Sums (T 1) h) : x ∈ T h := by
  induction h generalizing x with
  | zero => exact (t.base x).mpr (sum_zero.mp w)
  | succ h ih =>
    obtain ⟨a,p,b,d,rfl⟩ := sum_succ.mp w
    rw [Nat.add_comm]
    exact t.plus _ _ _ _ p (ih d)

theorem Table.origin (t : Table T) : 0 ∈ T 0 := (t.base _).mpr rfl

def All (T : Nat → Set G) (n : Nat) := {x | ∃ i, i ≤ n ∧ x ∈ T i}

theorem Table.bound (t : Table T) (n : Nat) : (All T n).Finite := by
  induction n with
  | zero =>
    apply (t.finite 0).subset
    rintro _ ⟨i,e,p⟩
    rwa [show i=0 by omega] at p
  | succ n ih =>
    apply (ih.union (t.finite _)).subset
    rintro _ ⟨i,e,p⟩
    by_cases q : i=n+1
    · exact .inr (q ▸ p)
    · exact .inl ⟨i,by omega,p⟩

theorem Table.multiple (t : Table T) (p : x ∈ T h) (i : Nat) : i • x ∈ T (h*i) := by
  induction i with
  | zero => rw [Nat.mul_zero,zero_nsmul]; exact t.origin
  | succ i ih =>
    rw [Nat.mul_succ,succ_nsmul]
    exact t.plus _ _ _ _ ih p

def Window (T : Nat → Set G) (F : Set G) (n : Nat) : Set G :=
  Mix (fun a b => a-b) (Sums F n) (Plus (Sums F n) (All T n))

theorem Table.small_window (t : Table T) (f : F.Finite) (n : Nat) :
    (Window T F n).Finite :=
  finite_mix _ (sums_finite f n) (finite_mix _ (sums_finite f n) (t.bound n))

theorem window_incl (_t : Table T) (o : 0 ∈ F) {n i j : Nat} {y a b : G}
    (hi : h ≤ n) (ii : i ≤ n) (ji : j ≤ n) (u : a ∈ Sums F h)
    (d : b ∈ Sums F i) (p : y ∈ T j) :
    a - (b + y) ∈ Window T F n :=
  ⟨a,pad_zero o u hi,b+y,⟨b,pad_zero o d ii,y,⟨j,ji,p⟩,rfl⟩,rfl⟩

theorem letter_in_window (t : Table T) (o : 0 ∈ F) {n : Nat} (hn : 1 ≤ n) (p : x ∈ F) :
    x ∈ Window T F n := by
  simpa only [add_zero,sub_zero] using window_incl t o hn (Nat.zero_le _) (Nat.zero_le _)
    (sum_one.mpr p) (sums_zero F) t.origin

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {F : Set G} {x a b z : G}
  {e h i j ℓ : Nat}

theorem Table.weighted (t : Table T) (f : x ∈ Sums (T e) h) : x ∈ T (e*h) := by
  induction h generalizing x with
  | zero => rw [Nat.mul_zero,sum_zero.mp f]; exact t.origin
  | succ h ih =>
    obtain ⟨y,p,z,q,rfl⟩ := sum_succ.mp f
    rw [Nat.mul_succ,Nat.add_comm]
    exact t.plus _ _ _ _ p (ih q)

/-- If two multiplicities agree on the kernel their difference is a
multiple of e. The excess letters can therefore be absorbed by T. -/
theorem balance (m : Modulus G e) (t : Table T)
    (p : ∀ v : Kernel G e, i • v = j • v) (u : e • a ∈ T e) (v : e • b ∈ T (e*h))
    (r : z ∈ T ℓ) :
    ∃ d k : Nat, ∃ s ∈ T k,
      i • a + (j • b + z) = d • (a+b) + s ∧ (h+1)*d+k = i+(h*j+ℓ) := by
  rcases Nat.le_total i j with ij | ji
  · obtain ⟨n,rfl⟩ := m.difference ij (fun x => (p x).symm)
    refine ⟨i,e*h*n+ℓ,n • (e • b)+z,t.plus _ _ _ _ (t.multiple v n) r,?_,?_⟩
    · rw [add_nsmul,mul_nsmul,nsmul_add]
      ac_rfl
    · rw [Nat.succ_mul,Nat.mul_add,← Nat.mul_assoc h e n,Nat.mul_comm h e]
      omega
  · obtain ⟨n,rfl⟩ := m.difference ji p
    refine ⟨j,e*n+ℓ,n • (e • a)+z,t.plus _ _ _ _ (t.multiple u n) r,?_,?_⟩
    · rw [add_nsmul,mul_nsmul,nsmul_add]
      ac_rfl
    · rw [Nat.succ_mul]
      omega

/-- Split x into h terms with prescribed scalar images. Short sums in F
are whole copies of x together with an already certified residual. -/
theorem modular_split [Infinite G] (m : Modulus G e) (t : Table T)
    (f : F.Finite) (N : Nat) (hp : 0 < h) (g : Admissible T e h x) :
    ∃ P : Set G, P.Finite ∧ x ∈ Sums P h ∧ (2 ≤ h → ∃ a ∈ P, a ∉ F) ∧
      ∀ k ≤ N, ∀ y ∈ F, y ∈ Sums P k →
        ∃ d j : Nat, ∃ z ∈ T j, y = d • x + z ∧ h*d+j=k := by
  induction h generalizing F x with
  | zero => omega
  | succ h ih =>
    by_cases hz : h=0
    · subst h
      refine ⟨{x},Set.finite_singleton _,sum_one.mpr rfl,fun u => by omega,?_⟩
      intro k _ y _ s
      exact ⟨k,0,0,t.origin,by rw [sum_singleton s,add_zero],by omega⟩
    obtain ⟨_,⟨u,⟨b,rfl⟩⟩,q,v,y⟩ := sum_succ.mp g
    let mult := fun (s : G) (n : Nat) => n • s
    have k₁ := finite_mix (fun a b : G => a-b) f ((upto_fin N).image (mult x))
    have k₂ := finite_mix (fun a b : G => a-b) k₁ (t.bound N)
    obtain ⟨a,out,ea,dc⟩ := m.avoid_coset (f.union k₂) N b
    have ab : Admissible T e h (x-a) := by
      unfold Admissible
      rw [nsmul_sub,ea,← y,add_sub_cancel_left]
      exact v
    have k₃ := finite_mix (fun s t : G => s-t) f ((upto_fin N).image (mult a))
    obtain ⟨Q,qf,w,_,test⟩ := ih k₃ (by omega) ab
    have d : Q ⊆ {a} ∪ Q := fun _ r => .inr r
    refine ⟨{a} ∪ Q,(Set.finite_singleton _).union qf,
      sum_succ.mpr ⟨a,.inl rfl,x-a,sum_mono w d,add_sub_cancel _ _⟩,
      fun _ => ⟨a,.inl rfl,fun r => out (.inl r)⟩,?_⟩
    intro k bound y yf p
    obtain ⟨i,j,b',c,l,s,bp,cp⟩ := sum_split p
    rw [sum_singleton bp] at s
    have iN : i ≤ N := by omega
    have cf : c ∈ Mix (fun s t : G => s-t) F (mult a '' upto N) :=
      ⟨y,yf,i • a,⟨i,iN,rfl⟩,by rw [← s]; exact add_sub_cancel_left _ _⟩
    obtain ⟨d,ℓ,z,r,mx,mh⟩ := test j (by omega) c cf cp
    rw [mx] at s
    have dN : d ≤ N := by
      have := Nat.le_mul_of_pos_left d (by omega : 0 < h)
      omega
    have eq : y-d • x-z = i • a-d • a := by
      rw [← s,nsmul_sub]
      abel
    have co := dc i d iN dN (.inr
      ⟨y-d • x,⟨y,yf,_,⟨d,dN,rfl⟩,rfl⟩,z,⟨ℓ,by omega,r⟩,eq⟩)
    have ua : e • a ∈ T e := ea.symm ▸ u
    have vb := t.weighted (sum_mono ab (Set.inter_subset_left))
    obtain ⟨j',k',z',w',s',l'⟩ := balance m t co ua vb r
    rw [add_sub_cancel] at s'
    exact ⟨j',k',z',w',s.symm.trans s',by omega⟩

end

open ProductIntersections (code code_inj task scheduled)

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {w : Nat → Nat × G}
  {e : Nat}

structure Ready (T : Nat → Set G) (e : Nat) : Prop where
  tab : Table T
  spare : (T e ∩ multiples G e).Nonempty
  check : ∀ h, ∀ x ∈ T h, Admissible T e h x

structure Schedule (T : Nat → Set G) (w : Nat → Nat × G) : Prop where
  order : ∀ n, (w n).1=0 ∨ 2 ≤ (w n).1
  value : ∀ n, (w n).2 ∈ T (w n).1
  covers : ∀ h, 2 ≤ h → ∀ x ∈ T h, ∃ n, w n = (h,x)

theorem schedule (t : Table T) : ∃ w, Schedule T w := by
  classical
  let L := fun h => (t.finite h).toFinset.toList
  let Request := fun n (p : Nat × G) =>
    2 ≤ p.1 ∧ ∃ j, code p.1 j = n ∧ (L p.1)[j]? = some p.2
  have unique : ∀ n p q, Request n p → Request n q → p=q := by
    rintro n ⟨h,x⟩ ⟨k,y⟩ ⟨_,j,s,a⟩ ⟨_,i,r,b⟩
    dsimp only at s r a b
    obtain ⟨u,v⟩ := code_inj (s.trans r.symm)
    subst k i
    rw [a] at b
    exact Prod.ext rfl (Option.some.inj b)
  let w := fun n => if f : ∃ p, Request n p then f.choose else (0,0)
  refine ⟨w,?_,?_,?_⟩
  · intro n
    unfold w
    split
    next f => exact .inr f.choose_spec.1
    next => exact .inl rfl
  · intro n
    unfold w
    split
    next f =>
      obtain ⟨j,_,b⟩ := f.choose_spec.2
      exact (t.finite _).mem_toFinset.mp (Finset.mem_toList.mp (List.mem_of_getElem? b))
    next => exact t.origin
  · intro h le x p
    have mem : x ∈ L h := Finset.mem_toList.mpr ((t.finite h).mem_toFinset.mpr p)
    obtain ⟨j,v⟩ := List.mem_iff_getElem?.mp mem
    have q : Request (code h j) (h,x) := ⟨le,j,rfl,v⟩
    have f : ∃ p, Request (code h j) p := ⟨_,q⟩
    refine ⟨code h j,?_⟩
    unfold w
    rw [dite_eq_left f]
    exact unique _ _ _ f.choose_spec q

structure Packet (T : Nat → Set G) (w : Nat → Nat × G) (n : Nat) (F P : Set G) : Prop where
  finite : P.Finite
  new : ∃ a ∈ P, a ∉ F
  target : (w (task n)).2 ∈ Sums P (w (task n)).1
  safe : ∀ k ≤ n, ∀ y ∈ Window T F n, y ∈ Sums P k → y ∈ T k

theorem packet [Infinite G] (m : Modulus G e) (r : Ready T e) (s : Schedule T w)
    (n : Nat) {F : Set G} (f : F.Finite) : ∃ P, Packet T w n F P := by
  have t := r.tab
  have a := s.value (task n)
  have small := f.union (t.small_window f n)
  rcases s.order (task n) with eq | le
  · obtain ⟨_,p,⟨b,rfl⟩⟩ := r.spare
    obtain ⟨v,out,vb,g⟩ := m.avoid_coset small n b
    have vT : e • v ∈ T e := vb.symm ▸ p
    refine ⟨{v},Set.finite_singleton _,⟨v,rfl,fun q => out (.inl q)⟩,?_,?_⟩
    · rw [eq] at a ⊢
      exact sum_zero.mpr ((t.base _).mp a)
    · intro k kn y yf w
      rw [sum_singleton w] at yf ⊢
      have u : k • v - (0:Nat) • v ∈ F ∪ Window T F n := by
        rw [zero_nsmul,sub_zero]
        exact .inr yf
      obtain ⟨i,si⟩ := m.difference (Nat.zero_le k) (g k 0 kn (Nat.zero_le _) u)
      rw [si,Nat.zero_add,mul_nsmul]
      exact t.multiple vT i
  · obtain ⟨P,p,d,h,k⟩ := modular_split m t small n (by omega) (r.check _ _ a)
    obtain ⟨v,u,out⟩ := h le
    refine ⟨P,p,⟨v,u,fun q => out (.inl q)⟩,d,?_⟩
    intro i bound y yF v
    obtain ⟨j,ℓ,z,u,rfl,rfl⟩ := k i bound y (.inr yF) v
    exact t.plus _ _ _ _ (t.multiple a j) u

structure Construction (T : Nat → Set G) (w : Nat → Nat × G)
    (F P : Nat → Set G) : Prop where
  start : F 0 = insert 0 (T 1)
  step : ∀ n, F (n+1) = F n ∪ P n
  sample : ∀ n, Packet T w n (F n) (P n)

theorem build [Infinite G] (m : Modulus G e) (r : Ready T e) (s : Schedule T w) :
    ∃ F P, Construction T w F P := by
  classical
  let new := fun (n : Nat) (U : Set G) =>
    if f : U.Finite then (packet m r s n f).choose else ∅
  have g : ∀ n U, U.Finite → Packet T w n U (new n U) := by
    intro n U f
    unfold new
    rw [dite_eq_left f]
    exact (packet m r s n f).choose_spec
  let F := accumulate (insert 0 (T 1)) new
  have fin : ∀ n, (F n).Finite := by
    intro n
    induction n with
    | zero => exact (r.tab.finite 1).insert 0
    | succ n ih => exact ih.union (g n _ ih).finite
  exact ⟨F,fun n => new n (F n),rfl,fun _ => rfl,fun n => g n _ (fin n)⟩

end

section
variable {G : Type u} [AddCommGroup G]
  {T F P : Nat → Set G} {w : Nat → Nat × G} {x : G} {h n q k : Nat}

theorem Construction.rise (c : Construction T w F P) (e : q ≤ n) : F q ⊆ F n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  induction j with
  | zero => exact fun _ p => p
  | succ j ih =>
    rw [Nat.add_succ,c.step]
    exact fun _ p => .inl (ih (by omega) p)

theorem Construction.zero (c : Construction T w F P) (n : Nat) : 0 ∈ F n := by
  apply c.rise (Nat.zero_le n)
  rw [c.start]
  exact .inl rfl

theorem Construction.core (c : Construction T w F P) (n : Nat) : T 1 ⊆ F n := by
  intro z p
  apply c.rise (Nat.zero_le n)
  rw [c.start]
  exact .inr p

theorem Construction.old (c : Construction T w F P) (e : k < n) : P k ⊆ F n := by
  intro z p
  apply c.rise (show k+1 ≤ n by omega)
  rw [c.step]
  exact .inr p

theorem Construction.contains (c : Construction T w F P) (q n : Nat) :
    Cut (T 1) P q n ⊆ F n := by
  rintro z (p | ⟨k,_,u,v⟩)
  · exact c.core n p
  · exact c.old u v

/-- Remove the latest group of summands. Any residual still needed by the
earlier groups is protected by that step's finite window. -/
theorem Construction.cut (c : Construction T w F P) (t : Table T) (hq : h ≤ q)
    (old : x ∈ Sums (F q) h) (n : Nat) :
    ∀ i j y z, i+j=h → y+z=x → y ∈ Sums (Cut (T 1) P q n) i → z ∈ T j → x ∈ T h := by
  have small : ∀ m, m ≤ q → Cut (T 1) P q m ⊆ T 1 := by
    rintro m mq a (d | ⟨k,qk,km,_⟩)
    · exact d
    · omega
  have base : ∀ m, m ≤ q → ∀ i j y z, i+j=h → y+z=x →
      y ∈ Sums (Cut (T 1) P q m) i → z ∈ T j → x ∈ T h := by
    intro m mq i j y z l s u v
    rw [← l,← s]
    exact t.plus _ _ _ _ (t.sums (sum_mono u (small m mq))) v
  induction n with
  | zero => exact base 0 (by omega)
  | succ n ih =>
    by_cases e : n+1 ≤ q
    · exact base _ e
    have qn : q ≤ n := by omega
    have inc : Cut (T 1) P q (n+1) ⊆ Cut (T 1) P q n ∪ P n := by
      rintro a (d | ⟨k,qk,kn,u⟩)
      · exact .inl (.inl d)
      · by_cases y : k = n
        · subst k
          exact .inr u
        · exact .inl (.inr ⟨k,qk,by omega,u⟩)
    intro i j y z l s u v
    obtain ⟨a,b,f,g,d,rfl,r,k⟩ := sum_split (sum_mono u inc)
    have xF := sum_mono old (c.rise qn)
    have rF := sum_mono r (c.contains q n)
    have win := window_incl t (c.zero n) (Nat.le_trans hq qn) (by omega) (by omega)
      xF rF v
    have e : x - (f+z) = g := by rw [← s]; abel
    rw [e] at win
    have gT := (c.sample n).safe b (by omega) g win k
    exact ih a (b+j) f (g+z) (by omega) ((add_assoc _ _ _).symm.trans s)
      r (t.plus _ _ _ _ gT v)

/-- The persistent sums are contained in the prescribed table. -/
theorem Construction.upper (c : Construction T w F P) (t : Table T)
    (p : ∀ q, x ∈ Sums (Tail (T 1) P q) h) : x ∈ T h := by
  have cap : ∀ z ∈ Tail (T 1) P 0, ∃ k, ∀ n, k ≤ n → z ∈ F n := by
    rintro z (e | ⟨i,_,e⟩)
    · exact ⟨0,fun n _ => c.core n e⟩
    · exact ⟨i+1,fun n r => c.old r e⟩
  obtain ⟨i,a⟩ := eventually_sum cap (p 0)
  let q := i+h
  have cap' : ∀ z ∈ Tail (T 1) P q, ∃ k, ∀ n, k ≤ n → z ∈ Cut (T 1) P q n := by
    rintro z (e | ⟨j,b,e⟩)
    · exact ⟨0,fun _ _ => .inl e⟩
    · exact ⟨j+1,fun _ r => .inr ⟨j,b,r,e⟩⟩
  obtain ⟨n,u⟩ := eventually_sum cap' (p q)
  exact c.cut t (show h ≤ q by unfold q; omega) (a q (by unfold q; omega)) n
    h 0 x 0 rfl (add_zero _) (u n (Nat.le_refl _)) t.origin

theorem Construction.strict (c : Construction T w F P) (t : Table T) :
    Strict (Tail (T 1) P) := by
  intro q
  obtain ⟨a,p,r⟩ := (c.sample q).new
  refine ⟨?_,a,.inr ⟨q,Nat.le_refl _,p⟩,?_⟩
  · rintro z (e | ⟨j,hj,u⟩)
    · exact .inl e
    · exact .inr ⟨j,by omega,u⟩
  · rintro (e | ⟨j,hj,u⟩)
    · exact r (c.core q e)
    · have aF := c.old hj p
      have win := letter_in_window (n:=j) t (c.zero j) (by omega) aF
      have aT := (c.sample j).safe 1 (by omega) a win (sum_one.mpr u)
      exact r (c.core q aT)

theorem Construction.lower (c : Construction T w F P) (s : Schedule T w) (t : Table T)
    (p : x ∈ T h) (q : Nat) : x ∈ Sums (Tail (T 1) P q) h := by
  by_cases big : 2 ≤ h
  · obtain ⟨j,t⟩ := s.covers h big x p
    obtain ⟨n,qn,b⟩ := ProductIntersections.scheduled j q
    have r := (c.sample n).target
    rw [b,t] at r
    exact sum_mono r (fun _ u => .inr ⟨n,qn,u⟩)
  · by_cases zero : h=0
    · subst h
      exact sum_zero.mpr ((t.base _).mp p)
    · have : h=1 := by omega
      subst h
      exact sum_one.mpr (.inl p)

end

section
variable {G : Type u} [AddCommGroup G] {T A : Nat → Set G} {e : Nat}

theorem Ready.realize [Infinite G] (m : Modulus G e) (r : Ready T e) :
    ∃ A, Strict A ∧ Persistent A = T := by
  obtain ⟨w,s⟩ := schedule r.tab
  obtain ⟨F,P,c⟩ := build m r s
  refine ⟨Tail (T 1) P,c.strict r.tab,?_⟩
  funext h
  exact Set.ext fun _ => ⟨fun v => c.upper r.tab v,fun p => c.lower s r.tab p⟩

theorem eventual (m : Modulus G e) (d : ∀ i j, i ≤ j → A j ⊆ A i) :
    ∃ q, ∀ z ∈ A q, e • z ∈ Persistent A e := by
  let C := {x | ∀ n, x ∈ A n}
  let X := fun h => ∀ z, z ∈ Persistent A h ↔ z ∈ Sums C h
  have r : Evidence C X A := ⟨d,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  exact r.residues m

theorem nonempty_row (m : Modulus G e) (d : ∀ i j, i ≤ j → A j ⊆ A i)
    (ne : ∀ i, (A i).Nonempty) : (Persistent A e ∩ multiples G e).Nonempty := by
  obtain ⟨q,p⟩ := eventual m d
  obtain ⟨z,t⟩ := ne q
  exact ⟨_,p z t,⟨z,rfl⟩⟩

/-- Compare exact rows, not just the set of successful orders. -/
theorem finite_rows [Infinite G] (m : Modulus G e) (f : ∀ h, (T h).Finite) :
    (∃ A, Strict A ∧ Persistent A = T) ↔ Ready T e := by
  refine ⟨?_,Ready.realize m⟩
  rintro ⟨A,s,rfl⟩
  have d : ∀ i j, i ≤ j → A j ⊆ A i := by
    intro i j le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    induction k with
    | zero => exact fun _ u => u
    | succ k ih => exact fun _ u => ih (by omega) ((s (i+k)).1 u)
  have ne : ∀ i, (A i).Nonempty := by
    intro i
    obtain ⟨z,p,_⟩ := (s i).2
    exact ⟨z,p⟩
  obtain ⟨q,r⟩ := eventual m d
  exact ⟨⟨f,fun _ => ⟨fun p => sum_zero.mp (p 0),fun a _ => sum_zero.mpr a⟩,
    fun _ _ _ _ p t n => sum_add (p n) (t n)⟩,nonempty_row m d ne,
    fun _ _ p => scalar_sum r (p q)⟩

end

open ProductIntersections

section
variable {G : Type u} [AddCommGroup G] {X : Nat → Prop} {e h : Nat} {x : G}
  {Q : Type v} {P : Q → Family G}

/-- The complement, with 0 included, is an additive submonoid omitting 1. -/
structure AdditiveFailures (X : Nat → Prop) : Prop where
  zero : ¬ X 0
  one : X 1
  plus : ∀ i j, ¬ X i → ¬ X j → ¬ X (i+j)

theorem empty_sum (hp : 0 < h) : x ∉ Sums (∅ : Set G) h := by
  intro v
  cases h with
  | zero => omega
  | succ h => obtain ⟨a,m,_⟩ := sum_succ.mp v; exact False.elim m

theorem fails (r : General.Realizes (additive G).op (fun _ => False) X P) (h : Nat) :
    ¬ X h ↔ ∃ x, ∀ q, x ∈ Sums {z | P q z} h := by
  constructor
  · intro u
    by_cases hp : 0 < h
    · obtain ⟨x,_,v⟩ := r.bad ⟨hp,u⟩
      exact ⟨x,fun q => (word_iff hp).mp (v q)⟩
    · rw [show h=0 by omega]
      exact ⟨0,fun _ => sums_zero _⟩
  · rintro ⟨x,v⟩ g
    obtain ⟨hp,t⟩ := (r.orders h).mp g
    exact empty_sum (x:=x) hp ((word_iff hp).mp ((t x).mpr fun q => (word_iff hp).mpr (v q)))

theorem additive_required (r : General.Realizes (additive G).op (fun _ => False) X P) :
    AdditiveFailures X := by
  refine ⟨fun p => Nat.lt_irrefl 0 (((r.orders 0).mp p).1),?_,?_⟩
  · apply Classical.byContradiction
    intro b
    obtain ⟨x,v⟩ := (fails r _).mp b
    exact (r.core x).mpr (fun q => sum_one.mp (v q))
  · intro i j a b
    obtain ⟨x,u⟩ := (fails r _).mp a
    obtain ⟨y,v⟩ := (fails r _).mp b
    exact (fails r _).mpr ⟨x+y,fun q => sum_add (u q) (v q)⟩

def ZeroRows (G : Type u) [AddCommGroup G] (X : Nat → Prop) (h : Nat) : Set G :=
  {x | x=0 ∧ ¬ X h}

theorem ready_zero (G : Type u) [AddCommGroup G] (s : AdditiveFailures X) (u : ¬ X e) :
    Ready (ZeroRows G X) e := by
  have p : 0 ∈ ZeroRows G X e ∩ multiples G e := ⟨⟨rfl,u⟩,⟨0,nsmul_zero _⟩⟩
  refine ⟨⟨fun _ => (Set.finite_singleton _).subset (fun _ v => v.1),
    fun _ => ⟨And.left,fun a => ⟨a,s.zero⟩⟩,?_⟩,⟨_,p⟩,?_⟩
  · rintro i j _ _ ⟨rfl,a⟩ ⟨rfl,b⟩
    exact ⟨zero_add _,s.plus i j a b⟩
  · rintro h _ ⟨rfl,_⟩
    unfold Admissible
    rw [nsmul_zero,← nsmul_zero h]
    exact sum_repeat h p

/-- Empty intersection, decreasing sequences. Positive failure orders
are closed under addition and must include the least positive finite-image
scalar if one exists. These conditions are also sufficient. -/
theorem empty_chain [Infinite G] (m : Modulus G e) :
    InFamily (additive G) (fun _ => False) X ↔ AdditiveFailures X ∧ ¬ X e := by
  constructor
  · rintro ⟨P,a,c,o⟩
    have r : General.Realizes (additive G).op (fun _ => False) X P :=
      ⟨fun z => (c z).symm,o⟩
    let A := fun n => {z | P n z}
    have dec : ∀ i j, i ≤ j → A j ⊆ A i := (original_chain.mp a).1
    obtain ⟨x,p,_⟩ := nonempty_row m dec a.1
    exact ⟨additive_required r,(fails r _).mpr ⟨x,p⟩⟩
  · rintro ⟨s,u⟩
    obtain ⟨A,strict,eq⟩ := (ready_zero G s u).realize m
    have r : Chain ∅ X A := by
      refine ⟨strict,?_,?_⟩
      · intro z
        refine ⟨fun p => False.elim p,?_⟩
        intro p
        have w : z ∈ Persistent A 1 := fun q => sum_one.mpr (p q)
        rw [eq] at w
        exact False.elim (w.2 s.one)
      · intro h hp
        constructor
        · intro g z
          refine ⟨?_,fun q => False.elim (empty_sum hp q)⟩
          intro p
          have w : z ∈ Persistent A h := p
          rw [eq] at w
          exact False.elim (w.2 g)
        · intro g
          apply Classical.byContradiction
          intro bad
          have w : (0:G) ∈ Persistent A h := by rw [eq]; exact ⟨rfl,bad⟩
          exact empty_sum hp ((g _).mp w)
    exact r.original s.zero

end

#print axioms finite_rows
#print axioms empty_chain
#print axioms Ready.realize
#print axioms nonempty_row
#print axioms modular_split

end Exact
end AbelianSpectra
