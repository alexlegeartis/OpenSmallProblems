import UlamTable

namespace OSP.UlamExact
private def t_e40 : Table := #[7036874286682,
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
90,
6,
22,
14,
90,
6,
22,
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
private theorem rows_e40_0 : checkRows (rep 4 ++ branch 4 false) t_e40 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_4 : checkRows (rep 4 ++ branch 4 false) t_e40 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_8 : checkRows (rep 4 ++ branch 4 false) t_e40 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_12 : checkRows (rep 4 ++ branch 4 false) t_e40 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_16 : checkRows (rep 4 ++ branch 4 false) t_e40 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_20 : checkRows (rep 4 ++ branch 4 false) t_e40 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_24 : checkRows (rep 4 ++ branch 4 false) t_e40 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_28 : checkRows (rep 4 ++ branch 4 false) t_e40 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_32 : checkRows (rep 4 ++ branch 4 false) t_e40 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_36 : checkRows (rep 4 ++ branch 4 false) t_e40 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_40 : checkRows (rep 4 ++ branch 4 false) t_e40 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e40_44 : checkRows (rep 4 ++ branch 4 false) t_e40 44 45=true := by decide +kernel
private theorem rows_e40 : checkRows (rep 4 ++ branch 4 false) t_e40 0 ((rep 4 ++ branch 4 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e40_0 (join_rows (by decide) (by decide) rows_e40_4 (join_rows (by decide) (by decide) rows_e40_8 (join_rows (by decide) (by decide) rows_e40_12 (join_rows (by decide) (by decide) rows_e40_16 (join_rows (by decide) (by decide) rows_e40_20 (join_rows (by decide) (by decide) rows_e40_24 (join_rows (by decide) (by decide) rows_e40_28 (join_rows (by decide) (by decide) rows_e40_32 (join_rows (by decide) (by decide) rows_e40_36 (join_rows (by decide) (by decide) rows_e40_40 rows_e40_44)))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e40 : checkSafe (rep 4 ++ branch 4 false) t_e40 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_0 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_8 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_16 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_24 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_32 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e40_40 : checkPrefRange (rep 4 ++ branch 4 false) t_e40 40 45=true := by decide +kernel
private theorem pref_e40 : checkPrefixes (rep 4 ++ branch 4 false) t_e40 = true := (join_pref (by decide) (by decide) pre_e40_0 (join_pref (by decide) (by decide) pre_e40_8 (join_pref (by decide) (by decide) pre_e40_16 (join_pref (by decide) (by decide) pre_e40_24 (join_pref (by decide) (by decide) pre_e40_32 pre_e40_40)))))
def cert_e40 : Certified (rep 4 ++ branch 4 false) := ⟨t_e40,rows_e40,safe_e40,pref_e40⟩
end OSP.UlamExact
