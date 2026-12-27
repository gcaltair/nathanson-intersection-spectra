import DetectorLaw

/-! Reading and writing products of prescribed length. -/
set_option autoImplicit false
namespace Nathanson.Detector
open Item Token
open scoped Pointwise

variable {V J : Type} {r : Rules V J}
  {A : Set (Item r)} {x y z : Item r} {h n : Nat} {U W : List (Token V J)}

def Offers (A : Set (Item r)) (U : List (Token V J)) :=
  ∀ a ∈ U, raw a [] ∈ A

structure Parts (A : Set (Item r)) (h : Nat) (U : List (Token V J)) : Prop where
  len : h ≤ U.length
  full : h = U.length → Offers A U

theorem single_part {a : Token V J} (p : raw a U ∈ A) : Parts A 1 (a::U) := by
  refine ⟨by simp,?_⟩
  cases U with
  | nil => exact fun _ b u => (List.mem_singleton.mp u).symm ▸ p
  | cons => simp

theorem Parts.join (p : Parts A h U) (q : Parts A n W) :
    Parts A (h+n) (U++W) := by
  have a := p.len
  have b := q.len
  refine ⟨by rw [List.length_append]; omega,?_⟩
  intro u t v
  rw [List.length_append] at u
  exact (List.mem_append.mp v).elim (p.full (by omega) t) (q.full (by omega) t)

theorem nonzero (d : x*y ≠ dead) :
    (∃ a L, x=raw a L) ∧ ∃ b W, y=raw b W := by
  cases x <;> cases y <;> first | exact False.elim (d rfl) | exact ⟨⟨_,_,rfl⟩,_,_,rfl⟩

theorem read_product (p : z ∈ power A (n+2)) (d : z ≠ dead) :
    ∃ L, Parts A (n+2) L ∧ norm r L=z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨x,m,y,b,rfl⟩ := Set.mem_mul.mp p
    obtain ⟨⟨a,U,rfl⟩,c,W,rfl⟩ := nonzero d
    exact ⟨_,(single_part m).join (single_part b),rfl⟩
  | succ n ih =>
    obtain ⟨x,m,y,b,rfl⟩ := Set.mem_mul.mp p
    obtain ⟨⟨a,U,rfl⟩,c,W,rfl⟩ := nonzero d
    obtain ⟨L,s,e⟩ := ih m (by simp)
    rw [norm_raw e] at s
    exact ⟨_,s.join (single_part b),rfl⟩

theorem with_singles (p : U ≠ []) (q : W ≠ []) (m : wrap r U ∈ A)
    (w : Offers A W) : norm r (U++W) ∈ power A (W.length+1) := by
  induction W using List.reverseRecOn with
  | nil => exact False.elim (q rfl)
  | append_singleton W a ih =>
    have f : raw a [] ∈ A := w _ (by simp)
    rw [List.length_append,List.length_singleton,←List.append_assoc]
    apply Set.mem_mul.mpr
    by_cases z : W=[]
    · subst W
      rw [List.append_nil,List.length_nil]
      exact ⟨_,m,_,f,compose_wrap r p (by simp : [a] ≠ [])⟩
    · have k : Offers A W := fun _ t => w _ (List.mem_append_left _ t)
      exact ⟨_,ih z k,_,f,compose_norm_left r (by simp [p]) (by simp : [a] ≠ [])⟩

theorem by_letters (p : Offers A U) (l : 2≤U.length) : norm r U ∈ power A U.length := by
  cases U with
  | nil => simp at l
  | cons a W =>
    have w : W≠[] := by rintro rfl; simp at l
    exact with_singles (by simp : [a]≠[]) w (p a (by simp)) (fun _ t => p _ (by simp [t]))

theorem nonatom {a : Token V J} (p : ∀ v, a≠atom v) : raw a [] ∈ core r := by
  intro v q
  exact p v (Item.raw.inj q).1

theorem by_quiet (p : Quiet U) : Offers (core r) U := by
  intro a m
  exact nonatom (fun v h => p v (h ▸ m))

theorem long_wrap (r : Rules V J) (p : 2 ≤ U.length) : wrap r U ∈ core r := by
  intro v q
  cases U with
  | nil => simp at p
  | cons a U =>
    cases U with
    | nil => simp at p
    | cons => cases q

theorem first_block (l : 2≤h) (b : h<U.length) (p : Quiet (U.drop (U.length+1-h))) :
    norm r U ∈ power (core r) h := by
  let i := U.length+1-h
  have t : 2≤i := by unfold i; omega
  have a : i<U.length := by unfold i; omega
  have w := by_quiet (r:=r) p
  have n : (U.take i).length=i := List.length_take_of_le a.le
  have d : U.drop i ≠ [] := by
    intro f
    have v := congrArg List.length f
    rw [List.length_drop,List.length_nil] at v
    omega
  have m : 2 ≤ (U.take i).length := by omega
  have f := with_singles (U:=U.take i) (by intro q; simp [q] at m) d (long_wrap r m) w
  rw [List.take_append_drop,List.length_drop,show U.length-i+1=h by unfold i; omega] at f
  exact f

theorem dead_power (r : Rules V J) (h : Nat) : dead ∈ power (core r) (h+1) := by
  have v : dead ∈ core r := by intro w g; cases g
  induction h with
  | zero => exact v
  | succ h ih => exact Set.mem_mul.mpr ⟨_,ih,_,v,rfl⟩

theorem power_left (A : Set (Item r)) (n : Nat) :
    power A (n+2)= A * power A (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power A (n+2) * A = A * (power A (n+1) * A)
    rw [ih,mul_assoc]

theorem after_singles (p : U ≠ []) (q : W ≠ []) (m : wrap r W ∈ A)
    (w : Offers A U) : norm r (U++W) ∈ power A (U.length+1) := by
  induction U with
  | nil => exact False.elim (p rfl)
  | cons a U ih =>
    have f : raw a [] ∈ A := w _ (by simp)
    rw [List.length_cons,power_left]
    apply Set.mem_mul.mpr
    by_cases e : U=[]
    · subst U
      exact ⟨_,f,_,m,compose_wrap r (by simp : [a]≠[]) q⟩
    have w' : Offers A U := fun b l => w b (by simp [l])
    exact ⟨_,f,_,ih e w',compose_norm_right r (by simp : [a]≠[])
      (by simp [q] : U++W ≠ [])⟩

theorem last_block (l : 2≤h) (b : h<U.length) (p : Quiet (U.take (h-1))) :
    norm r U ∈ power (core r) h := by
  have a : (U.take (h-1)).length=h-1 := List.length_take_of_le (by omega)
  have t : 2≤(U.drop (h-1)).length := by rw [List.length_drop]; omega
  have u : U.take (h-1)≠[] := by intro e; rw [e,List.length_nil] at a; omega
  have v : U.drop (h-1)≠[] := by intro e; rw [e,List.length_nil] at t; omega
  have g := after_singles u v (long_wrap r t) (by_quiet p)
  rwa [List.take_append_drop,a,show h-1+1=h by omega] at g

theorem proper_short (p : Valid r U) (t : ¬Terminal r U) (l : 2≤h) (b : h<U.length) :
    norm r U ∈ power (core r) h := by
  obtain ⟨P,Q,k,a⟩ := p
  by_cases e : P=[]
  · subst P
    rw [List.nil_append] at a
    have u : Q ≠ [] := by rintro rfl; exact t ⟨_,by simpa only [List.append_nil] using a⟩
    apply first_block l b
    rw [←List.take_append_drop (U.length+1-h) U] at a
    have v : U.take (U.length+1-h) ≠ [] := by
      intro g
      have f := congrArg List.length g
      rw [List.length_take_of_le (by omega),List.length_nil] at f
      omega
    exact fun _ m => a.inner v u _ m trivial
  apply last_block l b
  rw [←List.take_append_drop (h-1) U,←List.append_assoc,List.append_assoc
    (P++U.take (h-1))] at a
  have u : U.drop (h-1)++Q ≠ [] := by
    intro g
    have f := congrArg List.length g
    rw [List.length_append,List.length_drop,List.length_nil] at f
    omega
  exact fun _ m => a.inner e u _ m trivial

theorem lower_prize (r : Rules V J) (l : 2≤h) {k : Nat × J} (s : h<k.1+2) :
    prize k ∈ power (core r) h := by
  rcases k with ⟨_ | n,j⟩
  · simp only at s
    omega
  simp only at s
  let L : List (Token V J) := back n j :: filler (n+1)
  have t : Term r L (n+1,j) := .backup _ _
  have q : Quiet L := by intro v; simp [L]
  have a : L.length=n+2 := by simp [L]
  rw [←norm_eq t]
  rcases lt_or_eq_of_le (show h≤L.length by omega) with g|g
  · exact first_block l g fun _ m => q _ (List.mem_of_mem_drop m)
  rw [g]
  exact by_letters (by_quiet q) (by omega)

#print axioms proper_short
#print axioms lower_prize
end Nathanson.Detector
