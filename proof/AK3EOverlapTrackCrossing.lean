import AK3EOverlapPetalArrival

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open FreeGroup (invRev)

def departAt (n : Nat) (d : Bool) : V := pos n (if d then n else 0)
def arriveAt (n : Nat) (d : Bool) : V := pos n (if d then 0 else n)

theorem arriveAt_eq {n} (hn : 0<n) (d : Bool) : arriveAt n d=.inl (arrival d) := by
  cases d <;> simp [arriveAt,arrival,pos,show n≠0 by omega]

theorem petal_departure {n L d s a v} (B : BridgeStep n L d (.inl s) a v) :
    pside s=d ∧ (Sum.inl s : V)=departAt n d := by
  cases d
  · obtain ⟨i,hi,e,_,_⟩ := B
    obtain ⟨rfl,rfl⟩ := pos_before_inl hi e.symm
    exact ⟨rfl,e⟩
  · obtain ⟨i,hi,e,_,_⟩ := B
    obtain ⟨ie,rfl⟩ := pos_after_inl hi e.symm
    exact ⟨rfl,by simpa only [departAt,Bool.true_eq,ite_true,show i+1=n by omega] using e⟩

theorem track_must_cross {n L d u w} (_hn : 0<n)
    (A : Walk (BridgeStep n L d) (departAt n d) w u) (hne : w≠[])
    {s : Fin 22} (es : u=.inl s) : u=arriveAt n d := by
  obtain ⟨i,j,_,hj,ei,ej,H⟩ := bridge_motion A hne
  have i0 : (if d then n else 0)=i := pos_inj n ei
  have hw : 0 < w.length := List.length_pos_iff.mpr hne
  rcases coordinate_at_petal hj (ej.symm.trans es) with h | h
  · cases d
    · simp at i0 H
      omega
    · simpa [arriveAt,h.1] using ej
  · cases d
    · simpa [arriveAt,h.1] using ej
    · simp at i0 H
      omega

def TrackCross (n : Nat) (L : Nat→Letter) (d : Bool) (u v : V) (w : Word) : Prop :=
  ∃ p b q, w=p++b++q ∧ b≠[] ∧
    Walk (Step n L) u p (departAt n d) ∧
    Walk (BridgeStep n L d) (departAt n d) b (arriveAt n d) ∧
    Walk (Step n L) (arriveAt n d) q v

theorem trace_opposite_petals {n L u v w}
    (hn : 0 < n)
    (H : Walk (Step n L) u w v) (red : NoBack w)
    {s t : Fin 22} (eu : u=.inl s) (ev : v=.inl t)
    (different : pside s≠pside t) :
    TrackCross n L (pside s) u v w := by
  induction H generalizing s t with
  | nil =>
    have e := Sum.inl.inj (eu.symm.trans ev)
    subst t
    exact False.elim (different rfl)
  | @cons u z v a w e h ih =>
    rcases step_split e with P | ⟨d,B⟩
    · obtain ⟨i,j,ei,ej,k⟩ := P
      have se : i=s := Sum.inl.inj (ei.symm.trans eu)
      have js : pside j=pside s := (petal_side_check i a j k).symm.trans (congrArg pside se)
      obtain ⟨p,b,q,E,hnB,hd,F,T⟩ := ih (noBack_tail red) ej ev (js ▸ different)
      rw [js] at hd F T
      exact ⟨a::p,b,q,by simp [E],hnB,.cons e hd,F,T⟩
    · have B' : BridgeStep n L d (.inl s) a z := eu ▸ B
      obtain ⟨sd,P⟩ := petal_departure B'
      have ed := eu.trans P
      rw [sd]
      rcases split_first_petal h with Q | ⟨b,c,q,r,r',E,P,PE,S⟩
      · have F := bridge_uniform B Q red
        rw [ed] at F
        have arrive := track_must_cross hn F (by simp) ev
        exact ⟨[],a::w,[],by simp,by simp,by rw [ed]; exact .nil _,
          arrive ▸ F,by rw [←arrive]; exact .nil _⟩
      · obtain ⟨j,k,ej,ek,hP⟩ := PE
        have rd : NoBack (a::b) := by
          have rr : NoBack ((a::b)++c::q) := by simpa only [E,List.cons_append] using red
          exact List.IsChain.prefix rr (List.prefix_append _ _)
        have F := bridge_uniform B P rd
        rw [ed] at F
        have arrive := track_must_cross hn F (by simp) ej
        have PS : Step n L r c r' := by rw [ej,ek]; exact .petal hP
        exact ⟨[],a::b,c::q,by simp [E],by simp,by rw [ed]; exact .nil _,
          arrive ▸ F,by rw [←arrive]; exact .cons PS S⟩

theorem split_track {R u v p q} (H : Walk R u (p++q) v) :
    ∃ z, Walk R u p z ∧ Walk R z q v := by
  induction p generalizing u with
  | nil => exact ⟨u,.nil _,H⟩
  | cons a p ih =>
    cases H with
    | cons A rest =>
      obtain ⟨z,p',q'⟩ := ih rest
      exact ⟨z,.cons A p',q'⟩

theorem last_track {R u v p a} (H : Walk R u (p++[a]) v) :
    ∃ z, Walk R u p z ∧ R z a v := by
  obtain ⟨z,P,A⟩ := split_track H
  cases A with
  | cons k hs =>
    cases hs
    exact ⟨z,P,k⟩

theorem expose_track_crossing {n L d u v w} (hn : 0<n)
    (T : TrackCross n L d u v w) (red : NoBack w)
    (outside : ¬ OnSide (!d) v) :
    ∃ pre b sg post, w=pre++b++Short.period (arrival d) sg++post ∧
      Walk (BridgeStep n L d) (departAt n d) b (arriveAt n d) := by
  obtain ⟨p,b,q,e,hnB,_,B,Q⟩ := T
  let bp := b.dropLast
  let a := b.getLast hnB
  have split : bp++[a]=b := List.dropLast_concat_getLast hnB
  rw [←split] at B e
  obtain ⟨z,_,last⟩ := last_track B
  have Hred : NoBack (a::q) := by
    apply noBack_factor (p++bp) (a::q) []
    simpa only [List.append_nil,List.append_assoc,List.singleton_append] using (show NoBack (p++(bp++[a])++q) from e ▸ red)
  have A := bridge_arrival_exposes (by simpa only [←arriveAt_eq hn d] using last) 
    (by simpa only [←arriveAt_eq hn d] using Q) Hred outside
  obtain ⟨sg,rest,qrw,_⟩ := A
  exact ⟨p,bp++[a],sg,rest,by simp only [e,qrw,List.append_assoc],B⟩

open Lean in
run_cmd do
  for d in [``track_must_cross,``trace_opposite_petals,``split_track,``expose_track_crossing] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
