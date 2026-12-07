import UlamTable

namespace OSP.UlamExact
private def t_e01 : Table := #[439267649114,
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
private theorem rows_e01_0 : checkRows (rep 0 ++ branch 0 true) t_e01 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_4 : checkRows (rep 0 ++ branch 0 true) t_e01 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_8 : checkRows (rep 0 ++ branch 0 true) t_e01 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_12 : checkRows (rep 0 ++ branch 0 true) t_e01 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_16 : checkRows (rep 0 ++ branch 0 true) t_e01 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_20 : checkRows (rep 0 ++ branch 0 true) t_e01 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_24 : checkRows (rep 0 ++ branch 0 true) t_e01 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_28 : checkRows (rep 0 ++ branch 0 true) t_e01 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_32 : checkRows (rep 0 ++ branch 0 true) t_e01 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_36 : checkRows (rep 0 ++ branch 0 true) t_e01 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e01_40 : checkRows (rep 0 ++ branch 0 true) t_e01 40 41=true := by decide +kernel
private theorem rows_e01 : checkRows (rep 0 ++ branch 0 true) t_e01 0 ((rep 0 ++ branch 0 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e01_0 (join_rows (by decide) (by decide) rows_e01_4 (join_rows (by decide) (by decide) rows_e01_8 (join_rows (by decide) (by decide) rows_e01_12 (join_rows (by decide) (by decide) rows_e01_16 (join_rows (by decide) (by decide) rows_e01_20 (join_rows (by decide) (by decide) rows_e01_24 (join_rows (by decide) (by decide) rows_e01_28 (join_rows (by decide) (by decide) rows_e01_32 (join_rows (by decide) (by decide) rows_e01_36 rows_e01_40))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e01 : checkSafe (rep 0 ++ branch 0 true) t_e01 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_0 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_8 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_16 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_24 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_32 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e01_40 : checkPrefRange (rep 0 ++ branch 0 true) t_e01 40 41=true := by decide +kernel
private theorem pref_e01 : checkPrefixes (rep 0 ++ branch 0 true) t_e01 = true := (join_pref (by decide) (by decide) pre_e01_0 (join_pref (by decide) (by decide) pre_e01_8 (join_pref (by decide) (by decide) pre_e01_16 (join_pref (by decide) (by decide) pre_e01_24 (join_pref (by decide) (by decide) pre_e01_32 pre_e01_40)))))
def cert_e01 : Certified (rep 0 ++ branch 0 true) := ⟨t_e01,rows_e01,safe_e01,pref_e01⟩
end OSP.UlamExact
