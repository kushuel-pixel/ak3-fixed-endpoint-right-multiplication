import DipolePackets

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

/-- These two ports are successive paired ports along this rotation,
even when unpaired (dummy) slots lie between them. -/
def AliveInterval (p : Perm D) (es : List (D×D)) (a b : D) : Prop :=
  ∃ n : Nat, 0<n ∧ (p^n) a=b ∧
    ∀ j, 0<j → j<n → (p^j) a∉used es

omit [Finite D] [DecidableEq D] in
theorem interval_mono (p : Perm D) {old new : List (D×D)} {a b : D}
    (sub : ∀ d∈used new, d∈used old) (h : AliveInterval p old a b) :
    AliveInterval p new a b := by
  obtain ⟨n,np,eq,abs⟩ := h
  exact ⟨n,np,eq,fun j jp jn m => abs j jp jn (sub _ m)⟩

omit [Finite D] in
theorem interval_of_packet (ext : Perm D) (boxes : List (List D×List D)) (nd : (nested boxes).Nodup)
    (fix : ∀ d∈nested boxes, ext d=d)
    (B : List D×List D) (m : B∈boxes) (es : List (D×D)) (a b : D)
    (sub : [a,b].Sublist (packet B))
    (only : ∀ d∈packet B, d∈used es → d=a ∨ d=b) :
    AliveInterval (ext*pairedRotation boxes) es a b := by
  have ha : a∈packet B := sub.subset (by simp)
  have pw (n : Nat) := packet_power ext boxes nd fix B m a ha n
  obtain ⟨n,hp,eq,mid⟩ := sublist_adjacent_interval (box_nd nd B m) [] [] a b sub
  refine ⟨n,hp,(pw n).trans eq,?_⟩
  intro j jp jn mbr
  rw [pw j] at mbr
  have own (k : Nat) : ((packet B).formPerm^k) a∈packet B := by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact List.formPerm_apply_mem_of_mem ih
  have inP := own j
  have m' := only _ inP mbr
  exact mid j jp jn (by simp [m'])

inductive Suppression (p : Perm D) :
    List (D×D) → List (D×D) → List (D×D) → Prop
  | done (es) : Suppression p [] es es
  | step {a b todo old next final} :
      Spliced p a b old next → Suppression p todo next final →
      Suppression p ((a,b)::todo) old final

theorem suppress_all (p : Perm D) (todo : List (D×D)) :
    ∀ es, (used es).Nodup → gap p es=0 → (used todo).Nodup →
      (∀ d∈used todo, d∈used es) →
      (∀ e∈todo, AliveInterval p es e.1 e.2) →
      ∃ final, Suppression p todo es final ∧ (used final).Nodup ∧ gap p final=0 ∧
        ∀ d, d∈used final ↔ d∈used es ∧ d∉used todo := by
  induction todo with
  | nil =>
    intro es nd z _ _ _
    exact ⟨es,.done es,nd,z,by simp [used]⟩
  | cons e todo ih =>
    intro es nd z dt live ints
    obtain ⟨a,b⟩ := e
    change (a::b::used todo).Nodup at dt
    have dt1 := List.nodup_cons.mp dt
    have dt2 := List.nodup_cons.mp dt1.2
    have ab : a≠b := fun e => dt1.1 (List.mem_cons.mpr (.inl e))
    obtain ⟨n,np,eq,interval⟩ := ints (a,b) List.mem_cons_self
    obtain ⟨next,nd',z',step,mem⟩ := splice p es nd z a b ab
      (live a (by simp [used])) (live b (by simp [used])) n np eq interval
    have mid : ∀ d∈used todo, d∈used next := by
      intro d md
      exact (mem d).mpr ⟨live d (List.mem_cons_of_mem a (List.mem_cons_of_mem b md)),
        fun e => dt1.1 (List.mem_cons_of_mem _ (e ▸ md)),
        fun e => dt2.1 (e ▸ md)⟩
    have ints' : ∀ e∈todo, AliveInterval p next e.1 e.2 := fun e m =>
      interval_mono p (fun d md => ((mem d).mp md).1) (ints e (List.mem_cons_of_mem _ m))
    obtain ⟨out,hn,nn,nz,nmem⟩ := ih next nd' z' dt2.2 mid ints'
    refine ⟨out,.step step hn,nn,nz,?_⟩
    intro d
    rw [nmem,mem]
    simp only [used,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons,not_or]
    tauto

#print axioms interval_of_packet
#print axioms suppress_all
end AK3.SSeven.FreeCap.Dipole
