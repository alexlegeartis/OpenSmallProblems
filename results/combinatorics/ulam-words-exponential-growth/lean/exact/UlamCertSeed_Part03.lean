import UlamTable

namespace OSP.UlamExact
private def t_r0 : Table := #[107243098,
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
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_0 : checkRows (rep 0) t_r0 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_4 : checkRows (rep 0) t_r0 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_8 : checkRows (rep 0) t_r0 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_12 : checkRows (rep 0) t_r0 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_16 : checkRows (rep 0) t_r0 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_20 : checkRows (rep 0) t_r0 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_24 : checkRows (rep 0) t_r0 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r0_28 : checkRows (rep 0) t_r0 28 29=true := by decide +kernel
private theorem rows_r0 : checkRows (rep 0) t_r0 0 ((rep 0).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r0_0 (join_rows (by decide) (by decide) rows_r0_4 (join_rows (by decide) (by decide) rows_r0_8 (join_rows (by decide) (by decide) rows_r0_12 (join_rows (by decide) (by decide) rows_r0_16 (join_rows (by decide) (by decide) rows_r0_20 (join_rows (by decide) (by decide) rows_r0_24 rows_r0_28)))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r0 : checkSafe (rep 0) t_r0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r0_0 : checkPrefRange (rep 0) t_r0 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r0_8 : checkPrefRange (rep 0) t_r0 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r0_16 : checkPrefRange (rep 0) t_r0 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r0_24 : checkPrefRange (rep 0) t_r0 24 29=true := by decide +kernel
private theorem pref_r0 : checkPrefixes (rep 0) t_r0 = true := (join_pref (by decide) (by decide) pre_r0_0 (join_pref (by decide) (by decide) pre_r0_8 (join_pref (by decide) (by decide) pre_r0_16 pre_r0_24)))
def cert_r0 : Certified (rep 0) := ⟨t_r0,rows_r0,safe_r0,pref_r0⟩
end OSP.UlamExact
