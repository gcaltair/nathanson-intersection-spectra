import IntegerSchedule

/-!
At the limit, the only nonordinary mixed sums are individual markers
and incompatible pairs. A single test letter detects sums outside the
mixed table. Every additive subtable of the mixed table has openings.
-/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag)
variable {L : List Marker} {a b : Marker} {h : Nat} {x : Int} {T : Gen}

theorem marked (t : Tag) : ∃ a, marks a ∧ a.tag=t := by
  obtain ⟨n,_,v⟩ := serves (.introduce t) 0
  obtain ⟨a,p,q⟩ := v
  exact ⟨a,⟨n+1,p⟩,q⟩

theorem read_probe (p : ∀ c, core c → Mix core marks (h+1) (x+c)) : Mix core marks h x := by
  obtain ⟨n,_,v⟩ := serves (.probe h x) 0
  obtain ⟨M,c,i,j,r⟩ := v
  obtain ⟨L,e⟩ := r (global_protection (n+1) _ _ i j (p M (inclC _ _ c)))
  exact ⟨L,e.mono (inclC _) (inclD _)⟩

theorem absorb (e : Expr core marks L h x)
    (q : mass L < h ∨ 3 ≤ L.length ∨ ∃ a b, L=[a,b] ∧ Joint a b) :
    Fold core h x := by
  cases h with
  | zero => exact Fold.zero_iff.mpr e.cost_zero.2
  | succ d =>
    obtain ⟨m,r⟩ := locate e
    obtain ⟨n,k,v⟩ := serves (.represent d x) m
    have g := later k
    exact (v ⟨L,r.mono g.letter g.mark,q⟩).mono (inclC _)

theorem ordinary_or_defect (r : Mix core marks h x) :
    Fold core h x ∨ (∃ a, marks a ∧ h=cost a ∧ x=a.val) ∨
    ∃ a b, marks a ∧ marks b ∧ ¬ Joint a b ∧ h=cost a+cost b ∧ x=a.val+b.val := by
  obtain ⟨L,e⟩ := r
  obtain ⟨i,t,f,k,s⟩ := e.ordinary
  by_cases p : 0 < i
  · exact .inl (absorb e (.inl (by omega)))
  have j : i=0 := by omega
  subst i
  have m := Fold.zero_iff.mp f
  subst t
  simp only [Nat.zero_add,Int.zero_add] at k s
  subst h x
  match L with
  | [] => exact .inl (Fold.zero core)
  | [a] => exact .inr (.inl ⟨a,e.valid _ (by simp),by simp,by simp⟩)
  | [a,b] =>
    by_cases g : Joint a b
    · exact .inl (absorb e (.inr (.inr ⟨a,b,rfl,g⟩)))
    exact .inr (.inr ⟨a,b,e.valid _ (by simp),e.valid _ (by simp),g,by simp,by simp⟩)
  | _::_::_::_ => exact .inl (absorb e (.inr (.inl (by simp))))

theorem every_opening (p : Compatible T) (u : ∀ h x, T h x → Mix core marks h x) :
    Openings T := by
  intro N d y k
  obtain ⟨n,_,g⟩ := serves (.reserve N d y) 0
  obtain ⟨M,b⟩ := g
  obtain ⟨no,safe⟩ := b T (fun h x i j t => global_protection (n+1) h x i j (u h x t)) p
  exact ⟨M,no,fun i j z w l v f t => safe i j z w l v f t fun e => k (Nat.le_trans e l)⟩

theorem exact_subtable (p : Compatible T) (u : ∀ h x, T h x → Mix core marks h x) :
    ∃ A, Strict A ∧ ∀ h z, Persist A h z ↔ T h z :=
  let r := rule_of_openings p (every_opening p u)
  ⟨tailSet r,strict_tailSet r,tail_exact r⟩

#print axioms ordinary_or_defect
#print axioms exact_subtable
theorem missing (h : Nat) : ∃ x, ¬ Mix core marks h x := by
  obtain ⟨a,p,u⟩ := marked (.ban h)
  have hi : h < cost a := by
    unfold cost weight
    rw [u,ProductIntersections.Encoding.height]
    omega
  refine ⟨a.val,?_⟩
  rintro ⟨L,r⟩
  have z : Fold core (cost a-h) 0 := by simpa using Fold.repeat (cost a-h) zero_core
  have g := r.add (Expr.nil marks z)
  rw [List.append_nil,Int.add_zero,show h+(cost a-h)=cost a by omega] at g
  have b := r.budget
  rw [global_rigidity.single a p _ g,mass_cons,mass_nil] at b
  omega

theorem marks_same_value {c d : Marker} (u : marks c) (v : marks d)
    (f : cost c = cost d) (g : c.val=d.val) : c=d := by
  have t := Expr.one core u
  rw [f,g] at t
  simpa using global_rigidity.single d v _ t

theorem unbounded_core : ¬ Bounded core := by
  rintro ⟨B,b⟩
  have p (n : Nat) := marked (.request [n])
  let a (n : Nat) := (p n).choose
  have ma (n : Nat) : marks (a n) := (p n).choose_spec.1
  have eq (n : Nat) : (a n).tag = .request [n] := (p n).choose_spec.2
  have co (n : Nat) : cost (a n) = 11 := by
    unfold cost weight
    rw [eq n]
    rfl
  have lim (n : Nat) : (a n).val.natAbs ≤ 12*B := by
    have e := (Expr.one core (ma n)).add (Expr.nil marks (Fold.one.mpr zero_core))
    rw [co n,Int.add_zero,List.append_nil] at e
    have r := absorb e (.inl (by simp [co]))
    exact r.abs_le b
  let i (n : Nat) := ((a n).val+↑(12*B)).toNat
  have inj : Function.Injective i := by
    intro n k g
    have u := lim n
    have v := lim k
    unfold i at g
    have e := marks_same_value (ma n) (ma k) ((co n).trans (co k).symm) (by omega)
    have f := congrArg Marker.tag e
    simpa [eq] using f
  obtain ⟨_,⟨n,rfl⟩,no⟩ := ProductIntersections.General.infinite_range inj (List.range (24*B+1))
  have hi := lim n
  apply no
  rw [List.mem_range]
  unfold i
  omega

#print axioms missing
#print axioms unbounded_core
end IntegerEncoding
