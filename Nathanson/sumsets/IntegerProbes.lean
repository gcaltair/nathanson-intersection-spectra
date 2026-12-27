import IntegerStages

/-! Adding a marked integer and testing a possible recovered sum. -/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag height)
variable {C : Family} {D : Marked} {L : List Marker} {h k B : Nat}
    {x M : Int} {a b : Marker} {s : Stage}

theorem Cap.new_pair (p : Cap C D B) (g : Rigidity C D)
    (big : ↑(k+k*B) < a.val) (l : cost a+B ≤ k) (q : D b)
    (e : Expr C (insertMark D a) L (cost a+cost b) (a.val+b.val)) :
    L = [a,b] ∨ L = [b,a] := by
  obtain ⟨u,v⟩ := p.marks b q
  obtain ⟨R,S,rfl,r⟩ := p.peel big (by omega) (by omega) e
  rcases List.append_eq_singleton_iff.mp (g.single b q _ r) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  · exact .inr rfl

theorem Cap.rigid_insert (p : Cap C D B) (g : Rigidity C D)
    (big : ↑(k+k*B) < a.val) (l : cost a+2*B ≤ k) : Rigidity C (insertMark D a) := by
  constructor
  · rintro b (rfl|q) L e
    · obtain ⟨R,S,rfl,r⟩ := p.peel big (h:=0) (x:=0) (by omega) (by simp)
        (by simpa using e)
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp r.cost_zero.1
      rfl
    · obtain ⟨u,v⟩ := p.marks b q
      exact g.single b q _ (p.avoid big (by omega) (by omega) e)
  · rintro b c (rfl|q) (rfl|t) bad L e
    · exact False.elim (bad (self_joint _))
    · exact p.new_pair g big (by omega) t e
    · rw [Nat.add_comm,Int.add_comm] at e
      exact (p.new_pair g big (by omega) q e).symm
    · obtain ⟨u,v⟩ := p.marks b q
      obtain ⟨i,j⟩ := p.marks c t
      have := Int.natAbs_add_le b.val c.val
      exact g.double b c q t bad _ (p.avoid big (by omega) (by omega) e)

theorem add_mark (s : Stage) (t : Tag) :
    ∃ u, Ext s u ∧ ∃ a, u.D a ∧ a.tag=t := by
  let k := s.K + weight t + 2*s.B
  let a : Marker := ⟨t,↑(k+k*s.B+1)⟩
  have big : ↑(k+k*s.B) < a.val := by unfold a; dsimp; omega
  have l : cost a + 2*s.B ≤ k := by change weight t+2*s.B ≤ k; unfold k; omega
  refine ⟨⟨s.C,insertMark s.D a,_,s.K,s.cap.insert_mark a,
    s.cap.rigid_insert s.rigid big l⟩,⟨fun _ => id,fun _ v => .inr v,Nat.le_refl _,?_⟩,
    ⟨a,.inl rfl,rfl⟩⟩
  rintro h x i j ⟨L,e⟩
  have : s.K ≤ k := by unfold k; omega
  exact ⟨L,s.cap.avoid big (by omega) (by omega) e⟩

theorem constant_fold (p : Fold (fun z => z=M) h x) : x=h*M := by
  obtain ⟨L,rfl,g,rfl⟩ := p
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨rfl,g⟩ := List.forall_mem_cons.mp g
    simp [ih g,Int.add_mul,Int.add_comm]

theorem split_probe (e : Expr (insertInt C M) D L h x) :
    ∃ i j t, h=i+j ∧ x=i*M+t ∧ Expr C D L j t := by
  obtain ⟨k,v,f,g,r⟩ := e.ordinary
  obtain ⟨i,j,u,t,w,z,p,q⟩ :=
    f.partition (P:=fun z => z=M) (Q:=C) (fun _ c => c)
  have eq := constant_fold p
  exact ⟨i,j+mass L,t+worth L,by omega,by omega,e.valid,⟨j,t,q,rfl,rfl⟩⟩

theorem probe_avoid (p : Cap C D B) (big : ↑(k+k*B) < M)
    (u : h ≤ k) (v : x.natAbs ≤ k) (e : Expr (insertInt C M) D L h x) : Expr C D L h x := by
  obtain ⟨i,j,t,a,b,r⟩ := split_probe e
  have m := p.bound r
  have g := Nat.mul_le_mul_right B (show j ≤ k by omega)
  cases i with
  | zero => simp only [Int.natCast_zero,Int.zero_mul,Int.zero_add,Nat.zero_add] at a b
            rwa [a,b]
  | succ i =>
    have t₁ := Int.mul_nonneg (show (0:Int) ≤ i by omega) (show 0 ≤ M by omega)
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at b
    omega

theorem probe_read (p : Cap C D B) (big : ↑(k+k*B) < M)
    (u : h+1 ≤ k) (v : x.natAbs ≤ k) (e : Expr (insertInt C M) D L (h+1) (x+M)) :
    Expr C D L h x := by
  obtain ⟨i,j,t,a,b,r⟩ := split_probe e
  have m := p.bound r
  have g := Nat.mul_le_mul_right B (show j ≤ k by omega)
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.zero_mul] at b
    omega
  | succ i =>
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at b
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.zero_mul] at b
      rwa [show h=j by omega,show x=t by omega]
    | succ i =>
      have t₁ := Int.mul_nonneg (show (0:Int) ≤ i by omega) (show 0 ≤ M by omega)
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at b
      omega

theorem add_probe (s : Stage) (h : Nat) (x : Int) :
    ∃ u, Ext s u ∧ ∃ M, u.C M ∧ h+1 ≤ u.K ∧ (x+M).natAbs ≤ u.K ∧
      (Mix u.C u.D (h+1) (x+M) → Mix u.C u.D h x) := by
  let k := s.K + 2*s.B + (h+1) + x.natAbs
  let M : Int := ↑(k+k*s.B+1)
  have big : ↑(k+k*s.B) < M := by unfold M; omega
  have hi : s.K + 2*s.B + (h+1) + x.natAbs ≤ k := Nat.le_refl _
  have r : Rigidity (insertInt s.C M) s.D :=
    Rigidity.retain s (fun _ _ e => probe_avoid s.cap big (by omega) (by omega) e) rfl
  let K := s.K + (h+1) + (x+M).natAbs
  let u : Stage := ⟨insertInt s.C M,s.D,_,K,s.cap.insert_letter M,r⟩
  have step : Ext s u := by
    refine ⟨fun _ p => .inr p,fun _ => id,show s.K ≤ K by unfold K; omega,?_⟩
    rintro i v a b ⟨L,e⟩
    exact ⟨L,probe_avoid s.cap big (by omega) (by omega) e⟩
  refine ⟨u,step,M,.inl rfl,show h+1 ≤ K by unfold K; omega,
    show (x+M).natAbs ≤ K by unfold K; omega,?_⟩
  rintro ⟨L,e⟩
  exact ⟨L,(probe_read s.cap big (by omega) (by omega) e).mono step.letter step.mark⟩

#print axioms add_mark
#print axioms add_probe
end IntegerEncoding
