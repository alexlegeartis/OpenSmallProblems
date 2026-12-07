import UlamTable

namespace OSP.UlamExact
private def t_term1 : Table := #[6579802,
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
426,
46,
106,
14,
26,
6,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_0 : checkRows (S ++ term 1) t_term1 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_4 : checkRows (S ++ term 1) t_term1 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_8 : checkRows (S ++ term 1) t_term1 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_12 : checkRows (S ++ term 1) t_term1 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_16 : checkRows (S ++ term 1) t_term1 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_term1_20 : checkRows (S ++ term 1) t_term1 20 23=true := by decide +kernel
private theorem rows_term1 : checkRows (S ++ term 1) t_term1 0 ((S ++ term 1).length+1)=true :=
  (join_rows (by decide) (by decide) rows_term1_0 (join_rows (by decide) (by decide) rows_term1_4 (join_rows (by decide) (by decide) rows_term1_8 (join_rows (by decide) (by decide) rows_term1_12 (join_rows (by decide) (by decide) rows_term1_16 rows_term1_20)))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_term1 : checkSafe (S ++ term 1) t_term1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term1_0 : checkPrefRange (S ++ term 1) t_term1 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term1_8 : checkPrefRange (S ++ term 1) t_term1 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_term1_16 : checkPrefRange (S ++ term 1) t_term1 16 23=true := by decide +kernel
private theorem pref_term1 : checkPrefixes (S ++ term 1) t_term1 = true := (join_pref (by decide) (by decide) pre_term1_0 (join_pref (by decide) (by decide) pre_term1_8 pre_term1_16))
def cert_term1 : Certified (S ++ term 1) := ⟨t_term1,rows_term1,safe_term1,pref_term1⟩
end OSP.UlamExact
