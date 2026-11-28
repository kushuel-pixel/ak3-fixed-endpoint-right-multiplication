import AK3SSevenCurvHotThree

namespace AK3.SSeven.Curvature

structure TriBuckets where
  outgoing : VC→Fin 5→CutBucket
  first : VC→CutBucket
  points : Fin 5→List VC

def phasePointCheck (T : TriBuckets) (G : TurnGraph VC) : Bool :=
  (List.finRange 208).all (fun c=>decide (c∈T.points (G.residue c)))

theorem phasePoint_mem (T : TriBuckets) (G : TurnGraph VC) (P : phasePointCheck T G=true)
    (c : VC) (r : Fin 5) (H : G.residue c=r) : c∈T.points r := by
  apply H ▸ of_decide_eq_true (List.all_eq_true.mp P c (List.mem_finRange c))

def bucketCheck (T : TriBuckets) (M : VC→VC→Option Int) (b : VC) (r : Fin 5) : Bool :=
  (T.points r).all (fun c=>testedCell (T.outgoing b r) c (M b c))

theorem exact_bucket_mem (T : TriBuckets) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (P : phasePointCheck T G=true)
    (cap : ∀ a b w, M a b=some w→w≤6642)
    (b : VC) (r : Fin 5) (C : bucketCheck T M b r=true)
    (c : VC) (y : Int)
    (H : G.residue c=r) (Y : M b c=some y) (F : (T.outgoing b r).floor<y) :
    (c,y)∈(T.outgoing b r).edges :=
  testedCell_sound _ _ _ _ Y F (cap b c y Y) (List.all_eq_true.mp C c (phasePoint_mem T G P c r H))

def firstCheck3 (T : TriBuckets) (M : VC→VC→Option Int) (I : VC→VC) (a : VC) : Bool :=
  decide ((T.first a).floor≤3333) && (List.finRange 208).all (fun b =>
    if a.val≤(I b).val then cellCover (T.first a) b (M a b) else true)

theorem firstCheck_mem3 (T : TriBuckets) (M : VC→VC→Option Int) (I : VC→VC)
    (a b : VC) (x : Int) (P : firstCheck3 T M I a=true)
    (Ih : a.val≤(I b).val) (A : M a b=some x) (H : 3333 < x) :
    (b,x)∈(T.first a).edges := by
  simp only [firstCheck3,Bool.and_eq_true,decide_eq_true_eq] at P
  have E := List.all_eq_true.mp P.2 b (List.mem_finRange b)
  exact cellCover_sound _ _ _ _ A (lt_of_le_of_lt P.1 H) (by simpa only [ite_eq_left Ih] using E)

def firstCatalogue3 (T : TriBuckets) : List Hot3Edge :=
  (List.finRange 208).flatMap (fun a => (T.first a).edges.map (fun (b,x)=>(a,b,x)))

theorem firstCatalogue_mem3 (T : TriBuckets) (a b : VC) (x : Int)
    (H : (b,x)∈(T.first a).edges) : (a,b,x)∈firstCatalogue3 T :=
  List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨(b,x),H,rfl⟩⟩

end AK3.SSeven.Curvature
