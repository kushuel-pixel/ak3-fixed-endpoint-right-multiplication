import ChartCheck0
import ChartCheck1
import ChartCheck2
import ChartCheck3
import ChartCheck4
import ChartCheck5
import ChartCheck6

namespace AK3.SSeven.FreeCap.RawChart
open LiteralMirror
open Curvature hiding tape

theorem fixed_checks (i : Sheet) (s : Bool) :
    ((ports (faceWord i s)).all (portCheck i s))=true ∧
    (ports (faceWord i s)).length=(relator i).length := by
  fin_cases i
  · exact check0 s
  · exact check1 s
  · exact check2 s
  · exact check3 s
  · exact check4 s
  · exact check5 s
  · exact check6 s

theorem port_mem {w : Word} {j : Nat} (lt : j<w.length) (st : isT (letter w j)=true) :
    j∈ports w :=
  List.mem_filter.mpr ⟨List.mem_range.mpr lt,st⟩

structure PortData (i : Sheet) (s : Bool) (j : Nat) : Prop where
  supported : supportedCorner (readAt i s j)
  decode : decodeAt i s (readAt i s j).2.1=some j
  factor : factorAt (readAt i s j)=some (signFactor (letter (faceWord i s) j))
  coefficient : (↑(turnPower (readAt i s j) 0) : ZMod 5)=
    CoeffErasure.wordResidue (beforeTape (faceWord i s) j)
  next_bound : next i s j<(faceWord i s).length
  next_stable : isT (letter (faceWord i s) (next i s j))=true
  step : readAt i s (next i s j)=advanceCorner (readAt i s j) 1
  prev_next : prev i s (next i s j)=j
  mirror_bound : indexBack (faceWord i s) j<(faceWord i (!s)).length
  mirror_stable : isT (letter (faceWord i (!s)) (indexBack (faceWord i s) j))=true
  mirror_step : readAt i s j=reverseRay
    (readAt i (!s) (next i (!s) (indexBack (faceWord i s) j)))

theorem port_data (i : Sheet) (s : Bool) (j : Nat)
    (lt : j<(faceWord i s).length) (st : isT (letter (faceWord i s) j)=true) :
    PortData i s j := by
  have h := List.all_eq_true.mp (fixed_checks i s).1 j (port_mem lt st)
  unfold portCheck at h
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩

theorem readAt_inj {i : Sheet} {s : Bool} {j k : Nat}
    (a : PortData i s j) (b : PortData i s k)
    (h : readAt i s j=readAt i s k) : j=k := by
  have e := a.decode
  rw [h,b.decode] at e
  exact (Option.some.inj e).symm

theorem inverse_chart_forces_raw_reflection {i k : Sheet} {s v : Bool} {j q : Nat}
    (a : PortData i s j) (b : PortData k v q)
    (h : readAt i s j=reverseRay (readAt k v (next k v q))) :
    i=k ∧ v=(!s) ∧ q=indexBack (faceWord i s) j := by
  have eq : i=k := congrArg Prod.fst h
  subst k
  have sg : v=(!s) := by
    have e := congrArg (fun c : Corner => c.2.2) h
    change (!s)=!(!v) at e
    simpa using e.symm
  subst v
  have c := port_data i (!s) (indexBack (faceWord i s) j) a.mirror_bound a.mirror_stable
  have E := (h.symm.trans a.mirror_step)
  have e : readAt i (!s) (next i (!s) q)=
      readAt i (!s) (next i (!s) (indexBack (faceWord i s) j)) := by
    have e := congrArg reverseRay E
    simpa [reverseRay,readAt] using e
  have J := readAt_inj (port_data _ _ _ b.next_bound b.next_stable)
    (port_data _ _ _ c.next_bound c.next_stable) e
  exact ⟨rfl,rfl,b.prev_next.symm.trans ((congrArg (prev i (!s)) J).trans c.prev_next)⟩

#print axioms port_data
#print axioms inverse_chart_forces_raw_reflection
end AK3.SSeven.FreeCap.RawChart
