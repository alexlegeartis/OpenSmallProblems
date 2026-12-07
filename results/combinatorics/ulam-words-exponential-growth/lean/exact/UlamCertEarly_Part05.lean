import UlamTable

namespace OSP.UlamExact
private def t_e11 : Table := #[112452551599706,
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
private theorem rows_e11_0 : checkRows (rep 1 ++ branch 1 true) t_e11 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_4 : checkRows (rep 1 ++ branch 1 true) t_e11 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_8 : checkRows (rep 1 ++ branch 1 true) t_e11 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_12 : checkRows (rep 1 ++ branch 1 true) t_e11 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_16 : checkRows (rep 1 ++ branch 1 true) t_e11 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_20 : checkRows (rep 1 ++ branch 1 true) t_e11 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_24 : checkRows (rep 1 ++ branch 1 true) t_e11 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_28 : checkRows (rep 1 ++ branch 1 true) t_e11 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_32 : checkRows (rep 1 ++ branch 1 true) t_e11 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_36 : checkRows (rep 1 ++ branch 1 true) t_e11 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_40 : checkRows (rep 1 ++ branch 1 true) t_e11 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_44 : checkRows (rep 1 ++ branch 1 true) t_e11 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e11_48 : checkRows (rep 1 ++ branch 1 true) t_e11 48 49=true := by decide +kernel
private theorem rows_e11 : checkRows (rep 1 ++ branch 1 true) t_e11 0 ((rep 1 ++ branch 1 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e11_0 (join_rows (by decide) (by decide) rows_e11_4 (join_rows (by decide) (by decide) rows_e11_8 (join_rows (by decide) (by decide) rows_e11_12 (join_rows (by decide) (by decide) rows_e11_16 (join_rows (by decide) (by decide) rows_e11_20 (join_rows (by decide) (by decide) rows_e11_24 (join_rows (by decide) (by decide) rows_e11_28 (join_rows (by decide) (by decide) rows_e11_32 (join_rows (by decide) (by decide) rows_e11_36 (join_rows (by decide) (by decide) rows_e11_40 (join_rows (by decide) (by decide) rows_e11_44 rows_e11_48))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e11 : checkSafe (rep 1 ++ branch 1 true) t_e11 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_0 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_8 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_16 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_24 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_32 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_40 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e11_48 : checkPrefRange (rep 1 ++ branch 1 true) t_e11 48 49=true := by decide +kernel
private theorem pref_e11 : checkPrefixes (rep 1 ++ branch 1 true) t_e11 = true := (join_pref (by decide) (by decide) pre_e11_0 (join_pref (by decide) (by decide) pre_e11_8 (join_pref (by decide) (by decide) pre_e11_16 (join_pref (by decide) (by decide) pre_e11_24 (join_pref (by decide) (by decide) pre_e11_32 (join_pref (by decide) (by decide) pre_e11_40 pre_e11_48))))))
def cert_e11 : Certified (rep 1 ++ branch 1 true) := ⟨t_e11,rows_e11,safe_e11,pref_e11⟩
end OSP.UlamExact
