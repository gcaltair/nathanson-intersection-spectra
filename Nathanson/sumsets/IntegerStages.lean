import IntegerLetters

/-! Finite stages. An extension must preserve all old mixed sums in the
specified window, including all negative information in that window. -/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag height)

structure Stage where
  C : Family
  D : Marked
  B : Nat
  K : Nat
  cap : Cap C D B
  rigid : Rigidity C D

def start : Stage where
  C z := z=0
  D _ := False
  B := 0
  K := 0
  cap := ⟨by rintro _ rfl; simp,fun _ v => False.elim v⟩
  rigid := ⟨fun _ v => False.elim v,fun _ _ v => False.elim v⟩

structure Ext (s t : Stage) : Prop where
  letter : ∀ z, s.C z → t.C z
  mark : ∀ a, s.D a → t.D a
  size : s.K ≤ t.K
  back : ∀ {h x}, h ≤ s.K → x.natAbs ≤ s.K → Mix t.C t.D h x → Mix s.C s.D h x

variable {C E : Family} {D P : Marked} {L R : List Marker} {h k B : Nat}
    {x y : Int} {a b : Marker} {s t u : Stage}

theorem Ext.refl (s : Stage) : Ext s s :=
  ⟨fun _ => id,fun _ => id,Nat.le_refl _,fun _ _ => id⟩

theorem Ext.trans (p : Ext s t) (q : Ext t u) : Ext s u :=
  ⟨fun _ z => q.letter _ (p.letter _ z),fun _ z => q.mark _ (p.mark _ z),
    Nat.le_trans p.size q.size,fun h x m =>
      p.back h x (q.back (Nat.le_trans h p.size) (Nat.le_trans x p.size) m)⟩

theorem Rigidity.retain (s : Stage) (f : ∀ {L h x}, h ≤ 2*s.B → x.natAbs ≤ 2*s.B →
    Expr C D L h x → Expr s.C s.D L h x) (same : D = s.D) : Rigidity C D := by
  subst D
  constructor
  · intro a p L e
    obtain ⟨m,n⟩ := s.cap.marks a p
    exact s.rigid.single a p L (f (by omega) (by omega) e)
  · intro a b p q r L e
    obtain ⟨m,n⟩ := s.cap.marks a p
    obtain ⟨u,v⟩ := s.cap.marks b q
    have := Int.natAbs_add_le a.val b.val
    exact s.rigid.double a b p q r L (f (by omega) (by omega) e)

def insertMark (D : Marked) (a : Marker) : Marked := fun b => b=a ∨ D b
def insertInt (C : Family) (x : Int) : Family := fun z => z=x ∨ C z

theorem Cap.insert_mark (p : Cap C D B) (a : Marker) :
    Cap C (insertMark D a) (B+a.val.natAbs+cost a) := by
  constructor
  · intro z c
    have := p.letters z c
    omega
  · rintro b (rfl|z)
    · omega
    · obtain ⟨_,_⟩ := p.marks b z
      omega

theorem Cap.extend_core (p : Cap C D B) (b : ∀ z, E z → z.natAbs ≤ k) :
    Cap (fun z => C z ∨ E z) D (B+k) := by
  constructor
  · rintro z (c|e)
    · have := p.letters z c; omega
    · have := b z e; omega
  · intro a t
    obtain ⟨_,_⟩ := p.marks a t
    omega

theorem Cap.insert_letter (p : Cap C D B) (x : Int) :
    Cap (insertInt C x) D (B+x.natAbs) := by
  constructor
  · rintro z (rfl|c)
    · omega
    · have := p.letters z c; omega
  · intro a t
    obtain ⟨_,_⟩ := p.marks a t
    omega

theorem Expr.drop_mark (p : Expr C D (L++a::R) h x) :
    cost a ≤ h ∧ Expr C D (L++R) (h-cost a) (x-a.val) := by
  obtain ⟨i,t,f,g,k⟩ := p.ordinary
  rw [mass_append,mass_cons] at g
  rw [worth_append,worth_cons] at k
  refine ⟨by omega,⟨fun b u => p.valid _ ?_,⟨i,t,f,by rw [mass_append]; omega,
    by rw [worth_append]; omega⟩⟩⟩
  exact (List.mem_append.mp u).elim (fun v => List.mem_append_left _ v)
    (fun v => List.mem_append_right _ (List.mem_cons_of_mem a v))

theorem Expr.without_mark (p : Expr C (insertMark D a) L h x) (n : a ∉ L) :
    Expr C D L h x :=
  ⟨fun b r => (p.valid b r).resolve_left (fun e => n (e ▸ r)),p.ordinary⟩

theorem Cap.lower (p : Cap C D B) (pos : 0 ≤ a.val) (e : Expr C (insertMark D a) L h x) :
    -↑(h*B) ≤ (x : Int) := by
  have low (R : List Marker) (b : ∀ u ∈ R, insertMark D a u) : -↑(mass R*B) ≤ (worth R : Int) := by
    induction R with
    | nil => simp
    | cons u R ih =>
      obtain ⟨f,g⟩ := List.forall_mem_cons.mp b
      have v : -(B:Int) ≤ u.val := by
        rcases f with rfl|d
        · omega
        · have := (p.marks u d).1; omega
      have le : 0 < cost u := Nat.lt_of_lt_of_le (by decide) (weight_ge _)
      have m := Nat.le_mul_of_pos_left B le
      have w := ih g
      rw [worth_cons,mass_cons,Nat.add_mul]
      omega
  obtain ⟨i,t,f,j,k⟩ := e.ordinary
  have u := f.abs_le p.letters
  have w := low L e.valid
  rw [←j,Nat.add_mul]
  omega

/-- No large marker can occur in a small mixed sum. -/
theorem Cap.avoid (p : Cap C D B) (big : ↑(k+k*B) < a.val)
    (l : h ≤ k) (r : x.natAbs ≤ k) (e : Expr C (insertMark D a) L h x) :
    Expr C D L h x := by
  apply e.without_mark
  intro bad
  obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp bad
  obtain ⟨c,b⟩ := e.drop_mark
  have low := p.lower (by omega : 0 ≤ a.val) b
  have m := Nat.mul_le_mul_right B (show h-cost a ≤ k by omega)
  omega

/-- A small residual sum can be read after deleting the one new marker. -/
theorem Cap.peel (p : Cap C D B) (big : ↑(k+k*B) < a.val)
    (l : cost a+h ≤ k) (r : x.natAbs ≤ k)
    (e : Expr C (insertMark D a) L (cost a+h) (a.val+x)) :
    ∃ U V, L=U++a::V ∧ Expr C D (U++V) h x := by
  have need : a ∈ L := by
    apply Classical.byContradiction
    intro no
    have t := p.bound (e.without_mark no)
    have m := Nat.mul_le_mul_right B l
    omega
  obtain ⟨U,V,w⟩ := List.mem_iff_append.mp need
  subst L
  obtain ⟨_,f⟩ := e.drop_mark
  rw [show cost a+h-cost a=h by omega,show a.val+x-a.val=x by omega] at f
  exact ⟨U,V,rfl,p.avoid big (by omega) r f⟩

#print axioms Cap.peel
end IntegerEncoding
