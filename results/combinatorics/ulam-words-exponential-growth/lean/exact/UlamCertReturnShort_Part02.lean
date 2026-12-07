import UlamTable

namespace OSP.UlamExact
private def t_loopA : Table := #[9770919514,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_0 : checkRows (S ++ A) t_loopA 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_4 : checkRows (S ++ A) t_loopA 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_8 : checkRows (S ++ A) t_loopA 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_12 : checkRows (S ++ A) t_loopA 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_16 : checkRows (S ++ A) t_loopA 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_20 : checkRows (S ++ A) t_loopA 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_24 : checkRows (S ++ A) t_loopA 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_28 : checkRows (S ++ A) t_loopA 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_loopA_32 : checkRows (S ++ A) t_loopA 32 34=true := by decide +kernel
private theorem rows_loopA : checkRows (S ++ A) t_loopA 0 ((S ++ A).length+1)=true :=
  (join_rows (by decide) (by decide) rows_loopA_0 (join_rows (by decide) (by decide) rows_loopA_4 (join_rows (by decide) (by decide) rows_loopA_8 (join_rows (by decide) (by decide) rows_loopA_12 (join_rows (by decide) (by decide) rows_loopA_16 (join_rows (by decide) (by decide) rows_loopA_20 (join_rows (by decide) (by decide) rows_loopA_24 (join_rows (by decide) (by decide) rows_loopA_28 rows_loopA_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_loopA : checkSafe (S ++ A) t_loopA = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopA_0 : checkPrefRange (S ++ A) t_loopA 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopA_8 : checkPrefRange (S ++ A) t_loopA 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopA_16 : checkPrefRange (S ++ A) t_loopA 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopA_24 : checkPrefRange (S ++ A) t_loopA 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_loopA_32 : checkPrefRange (S ++ A) t_loopA 32 34=true := by decide +kernel
private theorem pref_loopA : checkPrefixes (S ++ A) t_loopA = true := (join_pref (by decide) (by decide) pre_loopA_0 (join_pref (by decide) (by decide) pre_loopA_8 (join_pref (by decide) (by decide) pre_loopA_16 (join_pref (by decide) (by decide) pre_loopA_24 pre_loopA_32))))
def cert_loopA : Certified (S ++ A) := ⟨t_loopA,rows_loopA,safe_loopA,pref_loopA⟩
end OSP.UlamExact
