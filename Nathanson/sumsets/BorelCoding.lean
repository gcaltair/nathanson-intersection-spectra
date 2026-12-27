import Diagonal

/-! Countable quantification, fixed-coordinate tests, and projection. -/
set_option autoImplicit false
namespace ProductIntersections.Encoding
universe u
variable {P Q : Family Baire} {α : Type u}

def join (x y : Baire) : Baire :=
  fun i => if i%2 = 0 then x (i/2) else y (i/2)
def left (w : Baire) : Baire := fun i => w (2*i)
def right (w : Baire) : Baire := fun i => w (2*i+1)

@[simp] theorem left_join (x y : Baire) : left (join x y) = x := by
  funext i
  unfold left join
  rw [ite_eq_left (by omega),show 2*i/2=i by omega]
@[simp] theorem right_join (x y : Baire) : right (join x y) = y := by
  funext i
  unfold right join
  rw [ite_eq_right (by omega),show (2*i+1)/2=i by omega]

theorem Analytic.project (p : Analytic P) : Analytic (fun x => ∃ y, P (join x y)) := by
  obtain ⟨R,c,e⟩ := p
  refine ⟨fun x w => R (join x (left w)) (right w),?_,?_⟩
  · intro x w h
    obtain ⟨n,g⟩ := c (join x (left w)) (right w) h
    refine ⟨2*n,fun u v a b => g _ _ ?_ ?_⟩
    · intro i l
      unfold join
      split
      · exact a _ (by omega)
      · exact b _ (by omega)
    · intro i l
      exact b _ (by omega)
  · intro x
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨z,f⟩ := (e _).mp h
      exact ⟨join y z,by simpa only [left_join,right_join]⟩
    rintro ⟨w,h⟩
    exact ⟨left w,(e _).mpr ⟨right w,h⟩⟩

theorem Borel.const (t : Prop) : Borel (fun _ => t) := .basic 0 fun _ _ _ => Iff.rfl

theorem Borel.bit (n : Nat) : Borel (fun w => bits w n) := by
  apply Borel.basic (n+1)
  intro x y a
  change x n ≠ 0 ↔ y n ≠ 0
  rw [a n (by omega)]

theorem Borel.every {A : Nat → Family Baire} (b : ∀ n, Borel (A n)) :
    Borel (fun x => ∀ n, A n x) := by
  apply (Borel.union fun n => (b n).compl).compl.congr
  intro x
  exact ⟨fun p n => Classical.byContradiction fun t => p ⟨n,t⟩,
    fun f ⟨n,h⟩ => h (f n)⟩

theorem Borel.or' (p : Borel P) (q : Borel Q) : Borel (fun x => P x ∨ Q x) := by
  let A := fun n : Nat => if n=0 then P else Q
  have b (n : Nat) : Borel (A n) := by unfold A; split <;> assumption
  apply (Borel.union b).congr
  intro x
  constructor
  · rintro ⟨n,h⟩
    unfold A at h
    split at h
    · exact .inl h
    · exact .inr h
  exact fun h => h.elim (fun t => ⟨0,t⟩) (fun t => ⟨1,t⟩)

theorem Borel.and' (p : Borel P) (q : Borel Q) : Borel (fun x => P x ∧ Q x) := by
  apply (p.compl.or' q.compl).compl.congr
  intro x
  exact ⟨fun e => ⟨Classical.byContradiction fun t => e (.inl t),
    Classical.byContradiction fun t => e (.inr t)⟩,
    fun e f => f.elim (fun h => h e.1) (fun h => h e.2)⟩

theorem Borel.imp (p : Borel P) (q : Borel Q) : Borel (fun x => P x → Q x) := by
  apply (p.and' q.compl).compl.congr
  exact fun _ => ⟨fun e a => Classical.byContradiction fun t => e ⟨a,t⟩,
    fun f v => v.2 (f v.1)⟩

theorem Borel.iff' (p : Borel P) (q : Borel Q) : Borel (fun x => P x ↔ Q x) := by
  apply ((p.imp q).and' (q.imp p)).congr
  exact fun _ => ⟨fun e => ⟨e.1,e.2⟩,fun f => ⟨f.mp,f.mpr⟩⟩

theorem Borel.any {f : α → Nat} (j : Function.Injective f)
    {A : α → Family Baire} (b : ∀ i, Borel (A i)) : Borel (fun x => ∃ i, A i x) := by
  classical
  let V : Nat → Family Baire := fun n => if h : ∃ i, f i = n then A h.choose else fun _ => False
  have s (n : Nat) : Borel (V n) := by
    unfold V
    split
    · exact b _
    · exact .const _
  apply (Borel.union s).congr
  intro x
  constructor
  · rintro ⟨n,t⟩
    unfold V at t
    split at t
    · exact ⟨_,t⟩
    · contradiction
  rintro ⟨i,t⟩
  have k : ∃ v, f v = f i := ⟨i,rfl⟩
  refine ⟨f i,?_⟩
  unfold V
  rw [dite_eq_left k,j k.choose_spec]
  exact t

theorem Borel.all {f : α → Nat} (j : Function.Injective f)
    {A : α → Family Baire} (b : ∀ i, Borel (A i)) : Borel (fun x => ∀ i, A i x) := by
  apply (Borel.any j fun i => (b i).compl).compl.congr
  intro x
  exact ⟨fun p i => Classical.byContradiction fun t => p ⟨i,t⟩,
    fun f ⟨i,h⟩ => h (f i)⟩

#print axioms Analytic.project
#print axioms Borel.all
end ProductIntersections.Encoding
