import SpectrumGraph

/-! # Reading powers and vertices from the product law -/

set_option autoImplicit false
namespace ProductIntersections.GraphCode
open E
universe u v

theorem split_word {S : Type u} {f : Law S} {A : Family S} {h : Nat} {x : S}
    (l : 0 < h) (w : Word f A (h+1) x) :
    ∃ y z, Word f A h y ∧ A z ∧ f y z = x := by
  obtain ⟨_,len,⟨a,t,rfl,rfl⟩,s⟩ := w
  obtain ⟨t,eq⟩ := (show ∃ R : List S, R.reverse=t from ⟨t.reverse,List.reverse_reverse t⟩)
  subst_vars
  cases t with
  | nil => simp at len; omega
  | cons z L =>
    rw [List.reverse_cons] at s len ⊢
    let t := L.reverse
    have l0 : t.length + 1 = h := by simpa [t] using len
    refine ⟨t.foldl f a,z,⟨a::t,l0,⟨a,t,rfl,rfl⟩,?_⟩,
      s _ (by simp),by simp [t]⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|m
    · exact s _ (by simp)
    exact s _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))

variable {V : Type u} {G : Graph V} {P : Family (E V)}
  {i : Key V} {h a : Nat} {L : Family V} {x : E V}

theorem two_letters (w : Word (mul G) P 2 x) :
    ∃ y z, P y ∧ P z ∧ mul G y z = x := by
  obtain ⟨y,z,hy,hz,e⟩ := split_word (h:=1) (by decide) w
  exact ⟨y,z,Word.one.mp hy,hz,e⟩

theorem core_two : Word (mul G) (Core L) 2 two :=
  (Word.one.mpr (show Core L base from True.intro)).snoc (show Core L base from True.intro)

theorem core_two_only (w : Word (mul G) (Core L) 2 x) : x = two := by
  obtain ⟨_,_,t,u,rfl⟩ := two_letters w
  exact core_pair t u

theorem core_long (k : 3 ≤ h) : Word (mul G) (Core L) h sink := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le k
  induction n with
  | zero => exact (core_two (G:=G) (L:=L)).snoc (show Core L base from True.intro)
  | succ n ih =>
    have g := (ih (by omega)).snoc (show Core L base from True.intro)
    rw [sink_mul] at g
    exact g

theorem core_long_only (k : 3 ≤ h) (w : Word (mul G) (Core L) h x) : x = sink := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le k
  induction n generalizing x with
  | zero =>
    obtain ⟨y,z,p,_,rfl⟩ := split_word (h:=2) (by decide) w
    rw [core_two_only p,two_mul]
  | succ n ih =>
    obtain ⟨y,z,p,_,rfl⟩ := split_word (h:=3+n) (by omega) w
    rw [ih (by omega) p,sink_mul]

theorem core_no_sink : ¬ Word (mul G) (Core L) 2 sink := by
  intro p
  have := core_two_only p
  contradiction

theorem atom_power (p : P (atom i)) (k : Nat) :
    Word (mul G) P (k+1) (castRod i k) := by
  induction k with
  | zero =>
    rw [castRod,ite_eq_left (show 1 < cap i by unfold cap; omega)]
    exact Word.one.mpr p
  | succ k ih =>
    have w := ih.snoc p
    unfold atom at w
    rw [cast_mul,Nat.add_zero] at w
    exact w

theorem atom_top (p : P (atom i)) : Word (mul G) P (cap i) (top (cap i)) := by
  have w := atom_power (G:=G) p (i.level+2)
  rw [castRod,ite_eq_right (show ¬i.level+2+1 < cap i by unfold cap; omega),
    ite_eq_left (show i.level+2+1 = cap i by rfl)] at w
  exact w

/-- A product of r+1 letters on a ray cannot have degree below r+1.
The minimum possible degree forces the first-degree generator to occur. -/
theorem read_rod (w : Word (mul G) P (h+1) (rod i a)) : h ≤ a ∧ (a=h → P (atom i)) := by
  induction h generalizing a with
  | zero => exact ⟨by omega,fun e => by subst a; exact Word.one.mp w⟩
  | succ h ih =>
    obtain ⟨y,z,t,u,e⟩ := split_word (h:=h+1) (by omega) w
    obtain ⟨b,c,rfl,rfl,rfl⟩ := rod_mul_inv G y z e
    have g := ih t
    exact ⟨by omega,fun _ => g.2 (by omega)⟩

theorem read_top (l : 2 ≤ h) (w : Word (mul G) P h (top a)) :
    ∃ i, cap i = a ∧ h ≤ a ∧ (a=h → P (atom i)) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le l
  rw [show h=k+1+1 by omega] at w ⊢
  obtain ⟨y,z,t,_,e⟩ := split_word (h:=k+1) (by omega) w
  obtain ⟨i,b,c,rfl,rfl,f⟩ := nontrivial G y z (by rw [e]; simp) (by rw [e]; simp)
  rw [f,castRod] at e
  split at e
  · contradiction
  split at e
  · obtain rfl := E.top.inj e
    have g := read_rod t
    exact ⟨i,rfl,by omega,fun _ => g.2 (by omega)⟩
  · contradiction

def Plain (P : Family (E V)) : Prop := ∀ i a, P (rod i a) → a=0

theorem rod_exact (s : Plain P) (w : Word (mul G) P (h+1) (rod i a)) : a=h := by
  induction h generalizing a with
  | zero => exact s i a (Word.one.mp w)
  | succ h ih =>
    obtain ⟨y,z,t,u,e⟩ := split_word (h:=h+1) (by omega) w
    obtain ⟨b,c,rfl,rfl,rfl⟩ := rod_mul_inv G y z e
    rw [ih t,s i c u,Nat.add_zero]

theorem no_letter (l : 2 ≤ h) (w : Word (mul G) P h x) :
    (∀ v n, x ≠ seed v n) ∧ ∀ i, x ≠ atom i := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [show h=k+1+1 by omega] at w
  obtain ⟨y,z,_,_,rfl⟩ := split_word (h:=k+1) (by omega) w
  by_cases s : mul G y z = sink
  · simp [s,atom]
  by_cases t : mul G y z = two
  · simp [t,atom]
  obtain ⟨j,a,b,rfl,rfl,g⟩ := nontrivial G y z s t
  rw [g,castRod]
  split
  · simp [atom]
  · split <;> simp [atom]

theorem no_two (l : 3 ≤ h) (w : Word (mul G) P h two) : False := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le l
  rw [show h=k+2+1 by omega] at w
  obtain ⟨y,z,t,_,e⟩ := split_word (h:=k+2) (by omega) w
  have a := no_letter (by omega) t
  cases y
  · exact a.1 _ _ rfl
  · rename_i i b
    have nb : b ≠ 0 := fun g => a.2 i (by rw [g]; rfl)
    cases z <;> simp [mul,nb] at e
    split at e
    · unfold castRod at e
      split at e
      · contradiction
      · split at e <;> contradiction
    · contradiction
  · rw [top_mul] at e; contradiction
  · rw [two_mul] at e; contradiction
  · rw [sink_mul] at e; contradiction

theorem plain_word (s : Plain P) (l : 2 ≤ h) (w : Word (mul G) P h x)
    (hs : x ≠ sink) (ht : x ≠ two) :
    ∃ i, P (atom i) ∧ (x = rod i (h-1) ∨ (x = top h ∧ cap i=h)) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le l
  rw [show h=k+1+1 by omega] at w ⊢
  obtain ⟨y,z,t,u,rfl⟩ := split_word (h:=k+1) (by omega) w
  obtain ⟨i,b,c,rfl,rfl,f⟩ := nontrivial G y z hs ht
  have be := rod_exact s t
  have ce := s i c u
  subst b c
  refine ⟨i,u,?_⟩
  rw [f,Nat.add_zero,castRod]
  split
  · exact .inl rfl
  split
  · rename_i e
    exact .inr ⟨by rw [e],e.symm⟩
  · rw [f,Nat.add_zero,castRod] at hs
    rename_i lt eq
    rw [ite_eq_right lt,ite_eq_right eq] at hs
    contradiction

#print axioms read_top
#print axioms plain_word
end ProductIntersections.GraphCode
