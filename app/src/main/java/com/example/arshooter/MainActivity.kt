package com.example.arshooter

import android.Manifest
import android.app.Activity
import android.content.pm.PackageManager
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RadialGradient
import android.graphics.RectF
import android.graphics.Shader
import android.media.AudioAttributes
import android.media.AudioManager
import android.media.SoundPool
import android.media.ToneGenerator
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.GLSurfaceView
import android.opengl.Matrix
import android.os.Build
import android.os.Bundle
import android.os.VibrationEffect
import android.os.Vibrator
import android.text.InputType
import android.view.*
import android.widget.*
import com.google.ar.core.*
import com.google.android.gms.nearby.Nearby
import com.google.android.gms.nearby.connection.AdvertisingOptions
import com.google.android.gms.nearby.connection.ConnectionInfo
import com.google.android.gms.nearby.connection.ConnectionLifecycleCallback
import com.google.android.gms.nearby.connection.ConnectionResolution
import com.google.android.gms.nearby.connection.ConnectionsClient
import com.google.android.gms.nearby.connection.DiscoveredEndpointInfo
import com.google.android.gms.nearby.connection.DiscoveryOptions
import com.google.android.gms.nearby.connection.EndpointDiscoveryCallback
import com.google.android.gms.nearby.connection.Payload
import com.google.android.gms.nearby.connection.PayloadCallback
import com.google.android.gms.nearby.connection.PayloadTransferUpdate
import com.google.android.gms.nearby.connection.Strategy
import org.json.JSONObject
import java.io.File
import java.net.HttpURLConnection
import java.net.URL
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.FloatBuffer
import javax.microedition.khronos.egl.EGLConfig
import javax.microedition.khronos.opengles.GL10
import kotlin.math.*
import kotlin.random.Random

class Enemy(var x: Float, var y: Float, var z: Float) {
    var sx = 0f; var sy = 0f; var sr = -1f; var d = 0f
    var chewing = false
    var hp = 1
    var phase = Random.nextFloat() * 6.28f
}
// Mũi tên cảnh báo ma ngoài màn hình (dx, dy là hướng trên màn hình)
class Warn(val dx: Float, val dy: Float, val chewing: Boolean)
// kind: 0 ma, 1 đối thủ ảo, 2 đối thủ thật (Cloud Anchors), 3 ma đang gặm máu
class Dot(val x: Float, val y: Float, val r: Float, val kind: Int, val d: Float = 0f, val hp: Int = 1)

class MainActivity : Activity(), GLSurfaceView.Renderer {
    private var session: Session? = null
    private var installRequested = false
    private lateinit var glView: GLSurfaceView
    private var tex = 0
    private var prog = 0
    private var texSet = false
    private var vw = 1
    private var vh = 1
    private var viewportChanged = false
    private val enemies = mutableListOf<Enemy>()
    private var last = System.nanoTime()
    private var spawnT = 0f
    private var blocked = false
    private var lastShot = 0L
    private var camPose: Pose? = null

    // ----- Trạng thái game -----
    @Volatile private var mode = 0          // 0 menu, 1 một người, 2 online
    @Volatile private var hp = 100
    @Volatile private var score = 0
    @Volatile private var result = 0        // online: 0 đang chơi, 1 thắng, 2 thua
    @Volatile private var dots: List<Dot> = emptyList()
    @Volatile private var warns: List<Warn> = emptyList()
    @Volatile private var alarmLevel = 0      // 0 yên, 1 ma tới gần, 2 ma đang gặm máu
    @Volatile private var alarmInt = 0f
    private var hpF = 100f
    private var tone: ToneGenerator? = null
    private var sp: SoundPool? = null
    private var shotId = 0
    private var biteId = 0
    @Volatile private var soundsReady = 0

    // ----- Online -----
    @Volatile private var myHits = 0
    @Volatile private var myYaw = 0f
    @Volatile private var myPitch = 0f
    @Volatile private var oppYaw = 0f
    @Volatile private var oppPitch = 0f
    @Volatile private var oppHits = 0
    @Volatile private var oppConnected = false
    @Volatile private var netMsg = ""
    @Volatile private var roomCode = ""
    @Volatile private var myId = ""
    @Volatile private var isHost = false
    @Volatile private var dbUrl = ""
    @Volatile private var netRunning = false
    @Volatile private var netGen = 0
    private var startYaw = 0f
    private var startYawSet = false
    private var oppSx = 0f
    private var oppSy = 0f
    private var oppSr = -1f

    // ----- Cùng phòng thật (Cloud Anchors) -----
    @Volatile private var shared = false
    @Volatile private var sharedState = 0   // 0 không dùng, 1 quét/chờ, 2 đang tải/nhận mốc, 3 sẵn sàng
    @Volatile private var sharedAnchor: Anchor? = null
    @Volatile private var sharedErr = ""
    @Volatile private var scanStartMs = 0L
    @Volatile private var resolving = false
    @Volatile private var lastResolveFail = 0L
    @Volatile private var myPx = 0f
    @Volatile private var myPy = 0f
    @Volatile private var myPz = 0f
    @Volatile private var myRdy = 0
    @Volatile private var oppPx = 0f
    @Volatile private var oppPy = 0f
    @Volatile private var oppPz = 0f
    @Volatile private var oppRdy = 0

    // ----- Bluetooth (Nearby Connections) + đồng bộ thủ công -----
    @Volatile private var syncManual = false
    @Volatile private var useNearby = false
    @Volatile private var nearbyEndpoint: String? = null
    @Volatile private var lastRecv = 0L
    private var connClient: ConnectionsClient? = null
    private var pendingNearby = 0
    private var wantCode = ""
    private val SERVICE_ID = "com.example.arshooter.duel"

    // ----- Giao diện -----
    private lateinit var menuScroll: ScrollView
    private lateinit var fireBtn: View
    private lateinit var exitBtn: Button
    private lateinit var anchorBtn: Button
    private lateinit var urlInput: EditText
    private lateinit var codeInput: EditText
    private lateinit var statusTv: TextView

    private fun fb(a: FloatArray): FloatBuffer =
        ByteBuffer.allocateDirect(a.size * 4).order(ByteOrder.nativeOrder())
            .asFloatBuffer().apply { put(a); position(0) }

    private val quad = fb(floatArrayOf(-1f, -1f, -1f, 1f, 1f, -1f, 1f, 1f))
    private val uvIn = fb(floatArrayOf(0f, 1f, 0f, 0f, 1f, 1f, 1f, 0f))
    private val uvOut = fb(FloatArray(8))

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        initSounds()
        val prefs = getSharedPreferences("crash", MODE_PRIVATE)
        val oldLog = prefs.getString("log", null)
        Thread.setDefaultUncaughtExceptionHandler { _, e ->
            prefs.edit().putString("log", android.util.Log.getStackTraceString(e).take(1200)).commit()
            android.os.Process.killProcess(android.os.Process.myPid())
        }
        glView = GLSurfaceView(this).apply {
            setEGLContextClientVersion(2)
            preserveEGLContextOnPause = true
            setRenderer(this@MainActivity)
            renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        }
        val root = FrameLayout(this)
        root.addView(glView)
        root.addView(Overlay())

        fireBtn = FireButton()
        fireBtn.visibility = View.GONE
        root.addView(fireBtn, FrameLayout.LayoutParams(dp(100), dp(100), Gravity.BOTTOM or Gravity.END)
            .apply { setMargins(0, 0, dp(20), dp(28)) })

        exitBtn = Button(this).apply {
            text = "THOÁT"; textSize = 14f
            setTextColor(Color.WHITE); setBackgroundColor(Color.DKGRAY)
            visibility = View.GONE
            setOnClickListener { leaveGame() }
        }
        root.addView(exitBtn, FrameLayout.LayoutParams(dp(90), dp(48), Gravity.BOTTOM or Gravity.START)
            .apply { setMargins(dp(20), 0, 0, dp(28)) })

        anchorBtn = Button(this).apply {
            text = "ĐẶT MỐC"; textSize = 16f
            setTextColor(Color.WHITE); setBackgroundColor(Color.rgb(30, 110, 220))
            visibility = View.GONE
            setOnClickListener { glView.queueEvent { if (syncManual) manualSync() else placeAnchor() } }
        }
        root.addView(anchorBtn, FrameLayout.LayoutParams(dp(150), dp(56), Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL)
            .apply { setMargins(0, 0, 0, dp(40)) })

        buildMenu(root)
        setContentView(root)

        if (oldLog != null) {
            prefs.edit().remove("log").apply()
            blocked = true
            showError("App bi crash lan truoc:\n" + oldLog)
        }
    }

    // ---------- Rung khi bắn ----------
    private fun buzz(ms: Long = 25L) {
        try {
            val vib: Vibrator? = getSystemService(Vibrator::class.java)
            if (vib == null) return
            if (Build.VERSION.SDK_INT >= 26) {
                vib.vibrate(VibrationEffect.createOneShot(ms, VibrationEffect.DEFAULT_AMPLITUDE))
            } else {
                @Suppress("DEPRECATION")
                vib.vibrate(ms)
            }
        } catch (e: Exception) { }
    }

    // ---------- 12 cấp độ khó tăng dần ----------
    private val KILLS_PER_LEVEL = 8
    @Volatile private var level = 1
    @Volatile private var kills = 0
    @Volatile private var won = false
    @Volatile private var bannerUntil = 0L
    @Volatile private var startLevel = 1
    private var gameT = 0f

    private fun spawnInterval() = max(0.7f, 2.2f - (level - 1) * 0.14f)   // giây giữa hai lần xuất hiện
    private fun maxGhosts() = 3 + (level - 1) * 4 / 5                       // số ma tối đa cùng lúc
    private fun ghostSpeed() = 0.25f + (level - 1) * 0.059f                 // m/giây
    private fun drainPerGhost() = 1f + (level - 1) * 0.09f                  // % máu mỗi giây mỗi con
    private fun sizeScale() = 1f - (level - 1) * 0.035f                     // ma nhỏ dần
    private fun ghostHp() = 1 + (level - 1) / 4                             // số phát để hạ: 1, 2, 3
    private fun spawnDist() = 3.5f - (level - 1) * 0.09f                    // ma xuất hiện gần dần
    private fun weaveAmt() = if (level < 5) 0f else 0.6f + (level - 5) * 0.12f  // bay ngoằn ngoèo

    private fun levelHint(l: Int): String = when (l) {
        1 -> "Diệt 8 con ma để lên cấp"
        5 -> "Ma cần 2 phát để hạ và bay ngoằn ngoèo!"
        9 -> "Ma cần 3 phát để hạ!"
        12 -> "Cấp cuối cùng! Cố lên!"
        else -> "Ma nhanh hơn, nhiều hơn, nhỏ hơn"
    }

    private fun onKill() {
        kills++
        if (kills >= KILLS_PER_LEVEL) {
            if (level >= 12) {
                won = true
                enemies.clear()
                alarmLevel = 0
            } else {
                level++
                kills = 0
                enemies.clear()
                hpF = min(100f, hpF + 20f)          // thưởng hồi 20% máu khi lên cấp
                hp = ceil(hpF).toInt()
                spawnT = -2f
                bannerUntil = System.currentTimeMillis() + 2500L
                alarmLevel = 0
            }
        }
    }

    // ---------- Âm thanh tự tạo bằng code: tiếng súng và tiếng cắn ----------
    private fun makeShotPcm(): ShortArray {
        val sr = 22050
        val n = (sr * 0.28f).toInt()
        val out = ShortArray(n)
        val rnd = java.util.Random(7)
        var lp = 0f
        var phase = 0.0
        for (i in 0 until n) {
            val t = i / sr.toFloat()
            val noise = rnd.nextFloat() * 2f - 1f
            lp += 0.35f * (noise - lp)
            val crack = noise * exp(-t * 90f)            // tiếng "đoàng" sắc ở đầu
            val body = lp * exp(-t * 14f)                // thân tiếng nổ trầm
            val f = 45f + 150f * exp(-t * 18f)           // tiếng bịch tụt tần số
            phase += 2.0 * PI * f / sr
            val thump = sin(phase).toFloat() * exp(-t * 16f)
            var v = 0.5f * crack + 1.1f * body + 0.6f * thump
            if (v > 1f) v = 1f
            if (v < -1f) v = -1f
            out[i] = (v * 30000f).toInt().toShort()
        }
        return out
    }

    private fun makeBitePcm(): ShortArray {
        val sr = 22050
        val n = (sr * 0.36f).toInt()
        val out = ShortArray(n)
        val rnd = java.util.Random(11)
        var prev = 0f
        val starts = floatArrayOf(0f, 0.17f)          // hai cú cắn "rộp rộp"
        for (i in 0 until n) {
            val t = i / sr.toFloat()
            val noise = rnd.nextFloat() * 2f - 1f
            val hi = noise - prev
            prev = noise
            var v = 0f
            for (st in starts) {
                val tt = t - st
                if (tt >= 0f && tt < 0.12f) {
                    val env = exp(-tt * 38f) * min(1f, tt * 800f)
                    val thud = sin(2.0 * PI * 120.0 * tt.toDouble()).toFloat() * exp(-tt * 30f)
                    v += 0.5f * hi * env + 0.7f * thud
                }
            }
            if (v > 1f) v = 1f
            if (v < -1f) v = -1f
            out[i] = (v * 28000f).toInt().toShort()
        }
        return out
    }

    private fun writeWav(file: File, pcm: ShortArray, sr: Int) {
        val dataLen = pcm.size * 2
        val bb = ByteBuffer.allocate(44 + dataLen).order(ByteOrder.LITTLE_ENDIAN)
        bb.put("RIFF".toByteArray()); bb.putInt(36 + dataLen); bb.put("WAVE".toByteArray())
        bb.put("fmt ".toByteArray()); bb.putInt(16)
        bb.putShort(1.toShort()); bb.putShort(1.toShort())
        bb.putInt(sr); bb.putInt(sr * 2)
        bb.putShort(2.toShort()); bb.putShort(16.toShort())
        bb.put("data".toByteArray()); bb.putInt(dataLen)
        for (x in pcm) bb.putShort(x)
        file.writeBytes(bb.array())
    }

    private fun initSounds() {
        try {
            val attrs = AudioAttributes.Builder()
                .setUsage(AudioAttributes.USAGE_GAME)
                .setContentType(AudioAttributes.CONTENT_TYPE_SONIFICATION)
                .build()
            val pool = SoundPool.Builder().setMaxStreams(8).setAudioAttributes(attrs).build()
            pool.setOnLoadCompleteListener { _, _, status ->
                if (status == 0) soundsReady++
            }
            val f1 = File(cacheDir, "shot.wav")
            writeWav(f1, makeShotPcm(), 22050)
            val f2 = File(cacheDir, "bite.wav")
            writeWav(f2, makeBitePcm(), 22050)
            shotId = pool.load(f1.absolutePath, 1)
            biteId = pool.load(f2.absolutePath, 1)
            sp = pool
        } catch (e: Exception) { }
    }

    private fun playShot() {
        if (soundsReady >= 2) sp?.play(shotId, 1f, 1f, 1, 0, 0.94f + Random.nextFloat() * 0.12f)
    }

    private fun playBite() {
        if (soundsReady >= 2) sp?.play(biteId, 0.95f, 0.95f, 1, 0, 0.95f + Random.nextFloat() * 0.1f)
    }

    // ---------- Báo động: bíp + rung ----------
    private fun alarmFx(strong: Boolean) {
        try {
            if (tone == null) tone = ToneGenerator(AudioManager.STREAM_MUSIC, 70)
            tone?.startTone(if (strong) ToneGenerator.TONE_PROP_BEEP2 else ToneGenerator.TONE_PROP_BEEP, if (strong) 200 else 100)
        } catch (e: Exception) { }
        if (strong) buzz(70L)
    }

    // ---------- Nút bắn: tròn, có biểu tượng đạn, giữ để bắn liên thanh ----------
    inner class FireButton : View(this@MainActivity) {
        private val paint = Paint(Paint.ANTI_ALIAS_FLAG)
        private var down = false
        private val ui = android.os.Handler(android.os.Looper.getMainLooper())
        private val tick = object : Runnable {
            override fun run() {
                if (!down) return
                if (mode != 0) { fire(); buzz() }
                ui.postDelayed(this, 200)
            }
        }

        override fun onTouchEvent(e: MotionEvent): Boolean {
            when (e.action) {
                MotionEvent.ACTION_DOWN -> {
                    down = true
                    invalidate()
                    ui.removeCallbacks(tick)
                    ui.post(tick)
                }
                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    down = false
                    ui.removeCallbacks(tick)
                    invalidate()
                }
            }
            return true
        }

        override fun onDraw(c: Canvas) {
            val w = width.toFloat(); val h = height.toFloat()
            val cx = w / 2f; val cy = h / 2f
            val r = min(w, h) / 2f - 4f
            paint.style = Paint.Style.FILL
            paint.color = if (down) Color.rgb(140, 20, 20) else Color.rgb(225, 45, 45)
            c.drawCircle(cx, cy, r, paint)
            paint.style = Paint.Style.STROKE
            paint.strokeWidth = r * 0.09f
            paint.color = Color.WHITE
            c.drawCircle(cx, cy, r * 0.9f, paint)

            // viên đạn
            paint.style = Paint.Style.FILL
            paint.color = Color.WHITE
            val bw = r * 0.36f
            val bh = r * 0.95f
            val left = cx - bw / 2f
            val right = cx + bw / 2f
            val top = cy - bh / 2f
            val bottom = cy + bh / 2f
            val path = Path()
            path.moveTo(left, bottom)
            path.lineTo(left, top + bw)
            path.quadTo(left, top + bw * 0.2f, cx, top)
            path.quadTo(right, top + bw * 0.2f, right, top + bw)
            path.lineTo(right, bottom)
            path.close()
            c.drawPath(path, paint)
            paint.color = if (down) Color.rgb(140, 20, 20) else Color.rgb(225, 45, 45)
            c.drawRect(left, cy + bh * 0.12f, right, cy + bh * 0.2f, paint)
        }
    }

    // ---------- Menu ----------
    private fun buildMenu(root: FrameLayout) {
        val cfg = getSharedPreferences("cfg", MODE_PRIVATE)
        val menu = LinearLayout(this)
        menu.orientation = LinearLayout.VERTICAL
        menu.gravity = Gravity.CENTER
        menu.setPadding(dp(24), dp(24), dp(24), dp(24))

        fun lp(top: Int) = LinearLayout.LayoutParams(
            LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT
        ).apply { topMargin = dp(top) }

        fun label(t: String): TextView {
            val tv = TextView(this)
            tv.text = t; tv.setTextColor(Color.WHITE); tv.textSize = 15f; tv.gravity = Gravity.CENTER
            return tv
        }

        fun btn(title: String, action: () -> Unit): Button {
            val bt = Button(this)
            bt.text = title
            bt.setOnClickListener { action() }
            return bt
        }

        val title = TextView(this)
        title.text = "AR SHOOTER"; title.textSize = 30f
        title.setTextColor(Color.GREEN); title.gravity = Gravity.CENTER
        menu.addView(title)

        menu.addView(btn("CHƠI 1 NGƯỜI") { stopNearby(); startGame(1) }, lp(20))

        val levelTv = TextView(this)
        levelTv.text = "Cấp bắt đầu: $startLevel (1-12)"
        levelTv.setTextColor(Color.WHITE); levelTv.textSize = 16f; levelTv.gravity = Gravity.CENTER
        val minus = btn("−") {
            if (startLevel > 1) startLevel--
            levelTv.text = "Cấp bắt đầu: $startLevel (1-12)"
        }
        val plus = btn("+") {
            if (startLevel < 12) startLevel++
            levelTv.text = "Cấp bắt đầu: $startLevel (1-12)"
        }
        val levelRow = LinearLayout(this)
        levelRow.orientation = LinearLayout.HORIZONTAL
        levelRow.gravity = Gravity.CENTER
        levelRow.addView(minus, LinearLayout.LayoutParams(dp(64), LinearLayout.LayoutParams.WRAP_CONTENT))
        levelRow.addView(levelTv, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
        levelRow.addView(plus, LinearLayout.LayoutParams(dp(64), LinearLayout.LayoutParams.WRAP_CONTENT))
        menu.addView(levelRow, lp(8))

        menu.addView(label("Chơi 2 người qua Bluetooth (không cần Internet)"), lp(28))
        menu.addView(btn("TẠO PHÒNG BLUETOOTH") { beginNearby(true) }, lp(8))

        codeInput = EditText(this)
        codeInput.hint = "Mã phòng (4 số)"
        codeInput.setTextColor(Color.WHITE); codeInput.setHintTextColor(Color.GRAY)
        codeInput.inputType = InputType.TYPE_CLASS_NUMBER
        codeInput.setSingleLine(true)
        menu.addView(codeInput, lp(12))
        menu.addView(btn("VÀO PHÒNG BLUETOOTH") { beginNearby(false) }, lp(6))

        menu.addView(label("Chơi online qua Internet"), lp(28))
        menu.addView(label("Dán địa chỉ Firebase Database vào ô dưới:"), lp(4))

        urlInput = EditText(this)
        urlInput.hint = "https://...firebasedatabase.app"
        urlInput.setText(cfg.getString("url", ""))
        urlInput.setTextColor(Color.WHITE); urlInput.setHintTextColor(Color.GRAY)
        urlInput.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_URI
        urlInput.setSingleLine(true)
        menu.addView(urlInput, lp(6))

        menu.addView(btn("TẠO PHÒNG (đối thủ ảo)") { onHost(false) }, lp(12))
        menu.addView(btn("TẠO PHÒNG CÙNG PHÒNG THẬT") { onHost(true) }, lp(8))
        menu.addView(label("(Cùng phòng thật cần khóa API Google trong AndroidManifest)"), lp(2))
        menu.addView(btn("VÀO PHÒNG (Internet)") { onJoin() }, lp(12))

        statusTv = TextView(this)
        statusTv.textSize = 15f; statusTv.setTextColor(Color.YELLOW); statusTv.gravity = Gravity.CENTER
        menu.addView(statusTv, lp(16))

        menuScroll = ScrollView(this)
        menuScroll.isFillViewport = true
        menuScroll.setBackgroundColor(Color.argb(235, 12, 16, 24))
        menuScroll.addView(menu, ViewGroup.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        root.addView(menuScroll, FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT))
    }

    private fun setStatus(msg: String) {
        runOnUiThread {
            statusTv.text = msg
            menuScroll.post { menuScroll.fullScroll(View.FOCUS_DOWN) }
        }
    }

    private fun readUrl(): String? {
        val u = urlInput.text.toString().trim()
        if (!u.startsWith("https://")) {
            setStatus("Cần dán địa chỉ Firebase Database (bắt đầu bằng https://)")
            return null
        }
        return u.trimEnd('/')
    }

    private fun onHost(sharedRoom: Boolean) {
        val u = readUrl() ?: return
        beginOnline(u, "", true, sharedRoom)
    }

    private fun onJoin() {
        val u = readUrl() ?: return
        val c = codeInput.text.toString().trim()
        if (c.length != 4) { setStatus("Nhập mã phòng gồm 4 số"); return }
        beginOnline(u, c, false, false)
    }

    // ---------- Bắt đầu / thoát game ----------
    private fun enableCloud() {
        try {
            val s = session ?: return
            val cfg = s.config
            cfg.cloudAnchorMode = Config.CloudAnchorMode.ENABLED
            s.configure(cfg)
        } catch (e: Exception) {
            sharedErr = "Không bật được Cloud Anchors: ${e.message}"
        }
    }

    private fun resetShared() {
        try { sharedAnchor?.detach() } catch (e: Exception) { }
        sharedAnchor = null
        sharedErr = ""
        scanStartMs = 0L
        resolving = false
        myRdy = 0; oppRdy = 0
        myPx = 0f; myPy = 0f; myPz = 0f
    }

    private fun startGame(m: Int) {
        glView.queueEvent {
            enemies.clear()
            hp = 100; score = 0; myHits = 0; oppHits = 0; result = 0
            oppSr = -1f; startYawSet = false; spawnT = 0f
            hpF = 100f; alarmLevel = 0; warns = emptyList()
            level = if (m == 1) startLevel else 1
            kills = 0; won = false; gameT = 0f
            bannerUntil = if (m == 1) System.currentTimeMillis() + 2500L else 0L
            dots = emptyList()
            resetShared()
            if (m != 2) { shared = false; syncManual = false }
            sharedState = if (m == 2 && shared) 1 else 0
            if (m == 2 && shared && !syncManual) enableCloud()
            mode = m
        }
        runOnUiThread {
            menuScroll.visibility = View.GONE
            fireBtn.visibility = View.VISIBLE
            exitBtn.visibility = View.VISIBLE
        }
    }

    private fun leaveGame() {
        val wasOnline = mode == 2
        val code = roomCode
        val id = myId
        val host = isHost
        val viaNearby = useNearby
        netRunning = false
        netGen++
        mode = 0
        stopNearby()
        useNearby = false
        if (wasOnline && !viaNearby && code.isNotEmpty()) {
            Thread {
                try {
                    if (host) http("DELETE", "/rooms/$code.json", null)
                    else http("DELETE", "/rooms/$code/$id.json", null)
                } catch (e: Exception) { }
            }.start()
        }
        glView.queueEvent {
            enemies.clear()
            hp = 100; score = 0; myHits = 0; oppHits = 0; result = 0
            oppSr = -1f; startYawSet = false
            hpF = 100f; alarmLevel = 0; warns = emptyList()
            oppConnected = false
            dots = emptyList()
            resetShared()
            sharedState = 0
        }
        netMsg = ""
        runOnUiThread {
            menuScroll.visibility = View.VISIBLE
            fireBtn.visibility = View.GONE
            exitBtn.visibility = View.GONE
            anchorBtn.visibility = View.GONE
            statusTv.text = ""
        }
    }

    @Suppress("DEPRECATION")
    override fun onBackPressed() {
        if (mode != 0) leaveGame() else super.onBackPressed()
    }

    // ---------- Cloud Anchors ----------
    // Chủ phòng: đặt mốc tại chỗ đang đứng rồi tải lên Google
    private fun placeAnchor() {
        if (sharedState != 1 || !isHost) return
        val s = session ?: return
        val cp = camPose ?: return
        try {
            val a = s.createAnchor(cp)
            sharedAnchor = a
            sharedState = 2
            sharedErr = ""
            s.hostCloudAnchorAsync(a, 1) { id: String?, st: Anchor.CloudAnchorState ->
                if (st == Anchor.CloudAnchorState.SUCCESS && id != null) {
                    sharedState = 3
                    publishAnchorId(id)
                } else {
                    try { a.detach() } catch (e: Exception) { }
                    sharedAnchor = null
                    sharedState = 1
                    scanStartMs = System.currentTimeMillis() - 8000L
                    sharedErr = "Tải mốc lỗi: $st"
                }
            }
        } catch (e: Exception) {
            sharedState = 1
            sharedErr = "Lỗi đặt mốc: ${e.message}"
        }
    }

    private fun publishAnchorId(id: String) {
        val code = roomCode
        Thread {
            try {
                http("PUT", "/rooms/$code/anchorId.json", "\"$id\"")
            } catch (e: Exception) {
                sharedErr = "Không gửi được mã mốc: ${e.message}"
            }
        }.start()
    }

    // Người vào phòng: nhận mốc từ Google dựa vào những gì camera nhìn thấy
    private fun resolveAnchor(id: String) {
        val s = session ?: return
        try {
            s.resolveCloudAnchorAsync(id) { a: Anchor?, st: Anchor.CloudAnchorState ->
                if (st == Anchor.CloudAnchorState.SUCCESS && a != null) {
                    sharedAnchor = a
                    sharedState = 3
                    sharedErr = ""
                } else {
                    resolving = false
                    sharedState = 1
                    lastResolveFail = System.currentTimeMillis()
                    sharedErr = "Chưa nhận ra khu vực ($st), đang thử lại..."
                }
            }
        } catch (e: Exception) {
            resolving = false
            sharedState = 1
            lastResolveFail = System.currentTimeMillis()
            sharedErr = "Lỗi nhận mốc: ${e.message}"
        }
    }

    // ---------- Đồng bộ thủ công (không cần Internet) ----------
    // Hai người đứng sát nhau, cùng nhìn một hướng, cùng bấm ĐỒNG BỘ.
    // Mốc chung = vị trí hiện tại + hướng nhìn ngang của camera (trục đứng theo trọng lực).
    private fun manualSync() {
        if (sharedState != 1 || !syncManual) return
        val s = session ?: return
        val cp = camPose ?: return
        try {
            val z = cp.zAxis
            val fx = -z[0]
            val fz = -z[2]
            val n = sqrt(fx * fx + fz * fz)
            if (n < 0.3f) {
                sharedErr = "Hãy cầm máy nhìn thẳng về phía trước\n(đừng chúc xuống hoặc ngửa lên)"
                return
            }
            val a = atan2(-fx / n, -fz / n)
            val rot = floatArrayOf(0f, sin(a / 2f), 0f, cos(a / 2f))
            val pose = Pose(floatArrayOf(cp.tx(), cp.ty(), cp.tz()), rot)
            sharedAnchor = s.createAnchor(pose)
            sharedErr = ""
            sharedState = 3
        } catch (e: Exception) {
            sharedErr = "Lỗi đồng bộ: ${e.message}"
        }
    }

    // ---------- Bluetooth (Google Nearby Connections) ----------
    private fun nearbyPerms(): Array<String> {
        val l = ArrayList<String>()
        if (Build.VERSION.SDK_INT >= 33) {
            l.add("android.permission.BLUETOOTH_SCAN")
            l.add("android.permission.BLUETOOTH_ADVERTISE")
            l.add("android.permission.BLUETOOTH_CONNECT")
            l.add("android.permission.NEARBY_WIFI_DEVICES")
        } else if (Build.VERSION.SDK_INT >= 31) {
            l.add("android.permission.BLUETOOTH_SCAN")
            l.add("android.permission.BLUETOOTH_ADVERTISE")
            l.add("android.permission.BLUETOOTH_CONNECT")
            l.add(Manifest.permission.ACCESS_FINE_LOCATION)
        } else {
            l.add(Manifest.permission.ACCESS_FINE_LOCATION)
        }
        return l.toTypedArray()
    }

    private fun beginNearby(hostRole: Boolean) {
        if (!hostRole && codeInput.text.toString().trim().length != 4) {
            setStatus("Nhập mã phòng gồm 4 số")
            return
        }
        pendingNearby = if (hostRole) 1 else 2
        val declared = declaredPerms()
        val perms = nearbyPerms().filter { declared.isEmpty() || it in declared }
        val missing = perms.filter { checkSelfPermission(it) != PackageManager.PERMISSION_GRANTED }
        if (missing.isEmpty()) {
            runNearby()
        } else {
            setStatus("Đang xin quyền: " + missing.joinToString(", ") { it.substringAfterLast('.') })
            requestPermissions(missing.toTypedArray(), 2)
        }
    }

    @Suppress("DEPRECATION")
    private fun declaredPerms(): Set<String> {
        return try {
            val pi = packageManager.getPackageInfo(packageName, PackageManager.GET_PERMISSIONS)
            (pi.requestedPermissions ?: emptyArray()).toSet()
        } catch (e: Exception) {
            emptySet()
        }
    }

    private fun isCorePerm(name: String): Boolean {
        return name.endsWith("BLUETOOTH_SCAN") || name.endsWith("BLUETOOTH_ADVERTISE") ||
            name.endsWith("BLUETOOTH_CONNECT") || name.endsWith("ACCESS_FINE_LOCATION")
    }

    private fun runNearby() {
        val role = pendingNearby
        pendingNearby = 0
        if (role == 0) return
        stopNearby()
        val client = Nearby.getConnectionsClient(this)
        connClient = client
        netGen++
        if (role == 1) {
            val code = (1000 + Random.nextInt(9000)).toString()
            roomCode = code
            wantCode = code
            isHost = true
            setStatus("Đang mở phòng $code...\nBáo mã này cho người kia rồi bấm VÀO PHÒNG BLUETOOTH trên máy họ")
            client.startAdvertising(code, SERVICE_ID, lifecycleCb,
                AdvertisingOptions.Builder().setStrategy(Strategy.P2P_POINT_TO_POINT).build())
                .addOnSuccessListener { setStatus("Phòng $code đã mở.\nĐọc mã $code cho người kia, rồi bấm VÀO PHÒNG BLUETOOTH trên máy họ.\nMàn hình sẽ tự vào game khi hai máy nối được.") }
                .addOnFailureListener { e -> setStatus("Lỗi mở phòng: ${e.message}") }
        } else {
            val code = codeInput.text.toString().trim()
            roomCode = code
            wantCode = code
            isHost = false
            setStatus("Đang tìm phòng $code...\nBật Bluetooth và đứng gần máy chủ phòng")
            client.startDiscovery(SERVICE_ID, discoveryCb,
                DiscoveryOptions.Builder().setStrategy(Strategy.P2P_POINT_TO_POINT).build())
                .addOnSuccessListener { setStatus("Đang tìm phòng $code...\nĐứng gần máy chủ phòng và giữ app mở.") }
                .addOnFailureListener { e -> setStatus("Lỗi tìm phòng: ${e.message}") }
        }
    }

    private fun stopNearby() {
        try {
            connClient?.stopAdvertising()
            connClient?.stopDiscovery()
            connClient?.stopAllEndpoints()
        } catch (e: Exception) { }
        nearbyEndpoint = null
    }

    private val lifecycleCb = object : ConnectionLifecycleCallback() {
        override fun onConnectionInitiated(endpointId: String, info: ConnectionInfo) {
            if (info.endpointName != wantCode || nearbyEndpoint != null) {
                connClient?.rejectConnection(endpointId)
                return
            }
            connClient?.acceptConnection(endpointId, payloadCb)
        }

        override fun onConnectionResult(endpointId: String, result: ConnectionResolution) {
            if (result.status.isSuccess) {
                nearbyEndpoint = endpointId
                try {
                    connClient?.stopAdvertising()
                    connClient?.stopDiscovery()
                } catch (e: Exception) { }
                onNearbyConnected()
            } else {
                setStatus("Kết nối thất bại (mã ${result.status.statusCode}). Hãy thử lại.")
            }
        }

        override fun onDisconnected(endpointId: String) {
            if (endpointId == nearbyEndpoint) {
                nearbyEndpoint = null
                oppConnected = false
                netMsg = "Mất kết nối Bluetooth"
            }
        }
    }

    private val discoveryCb = object : EndpointDiscoveryCallback() {
        override fun onEndpointFound(endpointId: String, info: DiscoveredEndpointInfo) {
            if (info.endpointName == wantCode && nearbyEndpoint == null) {
                setStatus("Đã thấy phòng $wantCode, đang kết nối...")
                connClient?.requestConnection(wantCode, endpointId, lifecycleCb)
                    ?.addOnFailureListener { e -> setStatus("Lỗi kết nối: ${e.message}") }
            }
        }

        override fun onEndpointLost(endpointId: String) { }
    }

    private val payloadCb = object : PayloadCallback() {
        override fun onPayloadReceived(endpointId: String, payload: Payload) {
            if (payload.type != Payload.Type.BYTES) return
            val bytes = payload.asBytes() ?: return
            try {
                val o = JSONObject(String(bytes))
                oppYaw = o.optDouble("yaw", 0.0).toFloat()
                oppPitch = o.optDouble("pitch", 0.0).toFloat()
                oppHits = o.optInt("hits", 0)
                oppPx = o.optDouble("px", 0.0).toFloat()
                oppPy = o.optDouble("py", 0.0).toFloat()
                oppPz = o.optDouble("pz", 0.0).toFloat()
                oppRdy = o.optInt("rdy", 0)
                lastRecv = System.currentTimeMillis()
                oppConnected = true
            } catch (e: Exception) { }
        }

        override fun onPayloadTransferUpdate(endpointId: String, update: PayloadTransferUpdate) { }
    }

    private fun onNearbyConnected() {
        useNearby = true
        shared = true
        syncManual = true
        netMsg = ""
        oppConnected = true
        lastRecv = System.currentTimeMillis()
        netRunning = true
        val gen = netGen
        startGame(2)
        Thread { nearbyLoop(gen) }.start()
    }

    private fun nearbyLoop(gen: Int) {
        while (netRunning && gen == netGen) {
            try {
                val ep = nearbyEndpoint
                if (ep != null) {
                    val msg = JSONObject()
                        .put("yaw", myYaw.toDouble())
                        .put("pitch", myPitch.toDouble())
                        .put("hits", myHits)
                        .put("px", myPx.toDouble())
                        .put("py", myPy.toDouble())
                        .put("pz", myPz.toDouble())
                        .put("rdy", myRdy).toString()
                    connClient?.sendPayload(ep, Payload.fromBytes(msg.toByteArray()))
                }
                oppConnected = nearbyEndpoint != null && System.currentTimeMillis() - lastRecv < 3000
                Thread.sleep(66)
            } catch (e: InterruptedException) {
                return
            } catch (e: Exception) { }
        }
    }

    override fun onDestroy() {
        super.onDestroy()
        stopNearby()
        try { tone?.release() } catch (e: Exception) { }
        try { sp?.release() } catch (e: Exception) { }
    }

    // ---------- Mạng (Firebase Realtime Database qua REST) ----------
    private fun http(method: String, path: String, body: String?): String {
        val c = URL(dbUrl + path).openConnection() as HttpURLConnection
        c.requestMethod = method
        c.connectTimeout = 4000
        c.readTimeout = 4000
        if (body != null) {
            c.doOutput = true
            c.setRequestProperty("Content-Type", "application/json")
            c.outputStream.use { it.write(body.toByteArray()) }
        }
        val code = c.responseCode
        val stream = if (code in 200..299) c.inputStream else c.errorStream
        val text = stream?.bufferedReader()?.use { it.readText() } ?: ""
        c.disconnect()
        if (code !in 200..299) throw RuntimeException("HTTP $code")
        return text
    }

    private fun beginOnline(url: String, codeIn: String, host: Boolean, sharedHost: Boolean) {
        getSharedPreferences("cfg", MODE_PRIVATE).edit().putString("url", url).apply()
        setStatus("Đang kết nối...")
        stopNearby()
        useNearby = false
        syncManual = false
        dbUrl = url
        isHost = host
        netGen++
        val gen = netGen
        Thread {
            try {
                val id = if (host) "p1" else "p2"
                var code = codeIn
                val initJson = JSONObject()
                    .put("yaw", 0.0).put("pitch", 0.0).put("hits", 0).put("seq", 0)
                    .put("px", 0.0).put("py", 0.0).put("pz", 0.0).put("rdy", 0).toString()
                var sharedRoom = sharedHost
                if (host) {
                    var tries = 0
                    while (true) {
                        code = (1000 + Random.nextInt(9000)).toString()
                        if (http("GET", "/rooms/$code.json", null).trim() == "null") break
                        tries++
                        if (tries >= 5) { setStatus("Không tạo được phòng, thử lại"); return@Thread }
                    }
                    http("PUT", "/rooms/$code/$id.json", initJson)
                    if (sharedHost) http("PUT", "/rooms/$code/shared.json", "true")
                } else {
                    val room = http("GET", "/rooms/$code.json", null).trim()
                    if (room == "null") { setStatus("Không tìm thấy phòng $code"); return@Thread }
                    val rj = JSONObject(room)
                    if (rj.has("p2")) { setStatus("Phòng đã đầy"); return@Thread }
                    sharedRoom = rj.has("shared")
                    http("PUT", "/rooms/$code/$id.json", initJson)
                }
                if (gen != netGen) return@Thread
                roomCode = code
                myId = id
                shared = sharedRoom
                oppConnected = false
                netMsg = ""
                netRunning = true
                runOnUiThread { startGame(2) }
                netLoop(gen, code, id)
            } catch (e: Exception) {
                setStatus("Lỗi kết nối: ${e.message}. Kiểm tra địa chỉ và Rules của Firebase.")
            }
        }.start()
    }

    private fun netLoop(gen: Int, code: String, id: String) {
        val other = if (id == "p1") "p2" else "p1"
        var seq = 0
        var tick = 0
        var lastSeq = -1
        var lastChange = System.currentTimeMillis()
        while (netRunning && gen == netGen) {
            try {
                seq++
                tick++
                val me = JSONObject()
                    .put("yaw", myYaw.toDouble())
                    .put("pitch", myPitch.toDouble())
                    .put("hits", myHits)
                    .put("seq", seq)
                    .put("px", myPx.toDouble())
                    .put("py", myPy.toDouble())
                    .put("pz", myPz.toDouble())
                    .put("rdy", myRdy).toString()
                http("PUT", "/rooms/$code/$id.json", me)
                val txt = http("GET", "/rooms/$code/$other.json", null).trim()
                val now = System.currentTimeMillis()
                if (txt != "null" && txt.isNotEmpty()) {
                    val o = JSONObject(txt)
                    oppYaw = o.optDouble("yaw", 0.0).toFloat()
                    oppPitch = o.optDouble("pitch", 0.0).toFloat()
                    oppHits = o.optInt("hits", 0)
                    oppPx = o.optDouble("px", 0.0).toFloat()
                    oppPy = o.optDouble("py", 0.0).toFloat()
                    oppPz = o.optDouble("pz", 0.0).toFloat()
                    oppRdy = o.optInt("rdy", 0)
                    val s = o.optInt("seq", -1)
                    if (s != lastSeq) { lastSeq = s; lastChange = now }
                    oppConnected = now - lastChange < 4000
                } else {
                    oppConnected = false
                }

                // Người vào phòng: lấy mã mốc do chủ phòng đăng lên
                if (shared && !isHost && sharedState == 1 && !resolving &&
                    tick % 7 == 0 && now - lastResolveFail > 3000) {
                    val a = http("GET", "/rooms/$code/anchorId.json", null).trim()
                    if (a != "null" && a.length > 2) {
                        val anchorId = a.trim('"')
                        resolving = true
                        sharedState = 2
                        glView.queueEvent { resolveAnchor(anchorId) }
                    }
                }
                netMsg = ""
                Thread.sleep(150)
            } catch (e: InterruptedException) {
                return
            } catch (e: Exception) {
                netMsg = "Lỗi mạng: ${e.message}"
                try { Thread.sleep(1000) } catch (x: InterruptedException) { return }
            }
        }
    }

    // ---------- Vòng đời ----------
    private fun showError(msg: String) {
        runOnUiThread {
            android.app.AlertDialog.Builder(this)
                .setTitle("Lỗi")
                .setMessage(msg)
                .setCancelable(false)
                .setPositiveButton("Đóng") { _, _ -> finish() }
                .show()
        }
    }

    override fun onResume() {
        super.onResume()
        if (blocked) return
        try {
            if (checkSelfPermission(Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
                requestPermissions(arrayOf(Manifest.permission.CAMERA), 1); return
            }
            if (session == null) {
                val av = ArCoreApk.getInstance().checkAvailability(this)
                if (av == ArCoreApk.Availability.UNSUPPORTED_DEVICE_NOT_CAPABLE) {
                    showError("Máy này không hỗ trợ ARCore nên không chạy được game AR.")
                    return
                }
                val st = ArCoreApk.getInstance().requestInstall(this, !installRequested)
                if (st == ArCoreApk.InstallStatus.INSTALL_REQUESTED) {
                    installRequested = true; return
                }
                session = Session(this).also { it.configure(Config(it)) }
            }
            session?.resume()
            glView.onResume()
        } catch (e: Throwable) {
            showError("Chi tiet loi: " + e.toString())
        }
    }

    override fun onPause() {
        super.onPause()
        glView.onPause()
        session?.pause()
    }

    override fun onRequestPermissionsResult(c: Int, p: Array<out String>, r: IntArray) {
        if (c == 2) {
            val denied = ArrayList<String>()
            for (i in p.indices) {
                if (i >= r.size || r[i] != PackageManager.PERMISSION_GRANTED) denied.add(p[i])
            }
            if (denied.none { isCorePerm(it) }) {
                runNearby()
            } else {
                pendingNearby = 0
                setStatus("Chưa được cấp: " + denied.joinToString(", ") { it.substringAfterLast('.') } +
                    "\nVào Cài đặt > Ứng dụng > AR Shooter > Quyền > Thiết bị ở gần để bật, rồi bấm lại.")
            }
            return
        }
        if (r.isEmpty() || r[0] != PackageManager.PERMISSION_GRANTED) {
            showError("Cần cấp quyền Camera cho app. Vào Cài đặt > Ứng dụng > AR Shooter > Quyền để bật.")
        }
    }

    // ---------- OpenGL: nền camera ----------
    private fun shader(type: Int, src: String): Int {
        val s = GLES20.glCreateShader(type)
        GLES20.glShaderSource(s, src); GLES20.glCompileShader(s); return s
    }

    override fun onSurfaceCreated(g: GL10?, c: EGLConfig?) {
        val t = IntArray(1)
        GLES20.glGenTextures(1, t, 0); tex = t[0]
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, tex)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
        val vs = shader(GLES20.GL_VERTEX_SHADER,
            "attribute vec4 aPos;attribute vec2 aTex;varying vec2 vTex;" +
            "void main(){gl_Position=aPos;vTex=aTex;}")
        val fs = shader(GLES20.GL_FRAGMENT_SHADER,
            "#extension GL_OES_EGL_image_external : require\n" +
            "precision mediump float;varying vec2 vTex;uniform samplerExternalOES uTex;" +
            "void main(){gl_FragColor=texture2D(uTex,vTex);}")
        prog = GLES20.glCreateProgram()
        GLES20.glAttachShader(prog, vs); GLES20.glAttachShader(prog, fs)
        GLES20.glLinkProgram(prog)
        texSet = false
    }

    override fun onSurfaceChanged(g: GL10?, w: Int, h: Int) {
        GLES20.glViewport(0, 0, w, h)
        vw = w; vh = h; viewportChanged = true
    }

    override fun onDrawFrame(g: GL10?) {
        GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT or GLES20.GL_DEPTH_BUFFER_BIT)
        val s = session ?: return
        if (!texSet) { s.setCameraTextureName(tex); texSet = true }
        if (viewportChanged) {
            @Suppress("DEPRECATION")
            s.setDisplayGeometry(windowManager.defaultDisplay.rotation, vw, vh)
            viewportChanged = false
        }
        val frame: Frame
        try { frame = s.update() } catch (e: Exception) { return }

        if (frame.hasDisplayGeometryChanged()) frame.transformDisplayUvCoords(uvIn, uvOut)
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        GLES20.glUseProgram(prog)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, tex)
        val ap = GLES20.glGetAttribLocation(prog, "aPos")
        val at = GLES20.glGetAttribLocation(prog, "aTex")
        GLES20.glEnableVertexAttribArray(ap); GLES20.glEnableVertexAttribArray(at)
        GLES20.glVertexAttribPointer(ap, 2, GLES20.GL_FLOAT, false, 0, quad)
        GLES20.glVertexAttribPointer(at, 2, GLES20.GL_FLOAT, false, 0, uvOut)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)

        // ---------- Logic game ----------
        val now = System.nanoTime()
        val dt = (now - last) / 1e9f
        last = now
        val cam = frame.camera
        if (cam.trackingState != TrackingState.TRACKING) return
        camPose = cam.pose
        val m = mode
        if (m == 0) { dots = emptyList(); return }

        val v = FloatArray(16); val p = FloatArray(16); val vp = FloatArray(16)
        cam.getViewMatrix(v, 0)
        cam.getProjectionMatrix(p, 0, 0.1f, 100f)
        Matrix.multiplyMM(vp, 0, p, 0, v, 0)

        if (m == 1) {
            var lvl = 0
            var inten = 0f
            val wl = ArrayList<Warn>()
            if (hp > 0 && !won) {
                spawnT += dt
                gameT += dt
                if (spawnT > spawnInterval() && enemies.size < maxGhosts()) {
                    spawnT = 0f
                    val a = Random.nextFloat() * 2f * PI.toFloat()
                    val d = spawnDist() + Random.nextFloat() * 1.5f
                    val w = cam.pose.transformPoint(
                        floatArrayOf(d * sin(a), Random.nextFloat() * 0.8f - 0.4f, -d * cos(a)))
                    val ne = Enemy(w[0], w[1], w[2])
                    ne.hp = ghostHp()
                    enemies.add(ne)
                }
                var drain = 0f
                var nearest = 99f
                for (e in enemies) {
                    val dx = cam.pose.tx() - e.x
                    val dy = cam.pose.ty() - e.y
                    val dz = cam.pose.tz() - e.z
                    val dist = sqrt(dx * dx + dy * dy + dz * dz)
                    e.d = dist
                    if (dist > 0.8f) {
                        // còn xa: bay lại gần
                        e.chewing = false
                        val sp0 = ghostSpeed()
                        val k = sp0 * dt / dist
                        e.x += dx * k; e.y += dy * k; e.z += dz * k
                        // các cấp cao: ma bay ngoằn ngoèo, khó ngắm hơn
                        val wv = weaveAmt()
                        if (wv > 0f) {
                            val hl = sqrt(dx * dx + dz * dz)
                            if (hl > 0.05f) {
                                val side = sin(gameT * 2.2f + e.phase) * wv * sp0 * dt
                                e.x += (-dz / hl) * side
                                e.z += (dx / hl) * side
                            }
                        }
                    } else {
                        // đã tới nơi: dừng lại gặm máu, mỗi con 1% mỗi giây
                        e.chewing = true
                        drain += drainPerGhost()
                    }
                    if (dist < nearest) nearest = dist
                    val q = FloatArray(4)
                    Matrix.multiplyMV(q, 0, vp, 0, floatArrayOf(e.x, e.y, e.z, 1f), 0)
                    if (q[3] > 0f) {
                        e.sx = (q[0] / q[3] + 1f) / 2f * vw
                        e.sy = (1f - q[1] / q[3]) / 2f * vh
                        e.sr = vw * 0.1f / max(dist, 0.3f) * 3f * sizeScale()
                    } else e.sr = -1f
                    if (dist < 3.5f) {
                        val onScreen = e.sr > 0f && e.sx >= 0f && e.sx <= vw && e.sy >= 0f && e.sy <= vh
                        if (!onScreen) {
                            val ve = FloatArray(4)
                            Matrix.multiplyMV(ve, 0, v, 0, floatArrayOf(e.x, e.y, e.z, 1f), 0)
                            wl.add(Warn(ve[0], -ve[1], e.chewing))
                        }
                    }
                }
                if (drain > 0f) {
                    hpF -= drain * dt
                    if (hpF < 0f) hpF = 0f
                    hp = ceil(hpF).toInt()
                }
                if (nearest < 99f) {
                    lvl = if (drain > 0f) 2 else if (nearest < 2.5f) 1 else 0
                    inten = if (lvl == 2) 1f else ((2.5f - nearest) / 2.5f).coerceIn(0f, 1f)
                }
            }
            alarmLevel = lvl
            alarmInt = inten
            warns = wl
            val list = ArrayList<Dot>()
            for (e in enemies) if (e.sr > 0f) list.add(Dot(e.sx, e.sy, e.sr, if (e.chewing) 3 else 0, 0f, e.hp))
            dots = list
        } else {
            // Hướng nhìn của mình (gửi cho đối thủ)
            val z = cam.pose.zAxis
            val fx = -z[0]; val fy = -z[1]; val fz = -z[2]
            val yaw = atan2(fx, fz)
            if (!startYawSet) { startYaw = yaw; startYawSet = true }
            var rel = yaw - startYaw
            val twoPi = 2f * PI.toFloat()
            while (rel > PI.toFloat()) rel -= twoPi
            while (rel < -PI.toFloat()) rel += twoPi
            myYaw = rel
            myPitch = asin(fy.coerceIn(-1f, 1f))

            val list = ArrayList<Dot>()
            if (!shared) {
                // Đối thủ ảo: xuất hiện cách bạn 3m, hướng theo hướng họ quay
                if (oppConnected && result == 0) {
                    val bearing = startYaw + oppYaw
                    val el = oppPitch
                    val ox = cam.pose.tx() + 3f * cos(el) * sin(bearing)
                    val oy = cam.pose.ty() + 3f * sin(el)
                    val oz = cam.pose.tz() + 3f * cos(el) * cos(bearing)
                    val q = FloatArray(4)
                    Matrix.multiplyMV(q, 0, vp, 0, floatArrayOf(ox, oy, oz, 1f), 0)
                    if (q[3] > 0f) {
                        oppSx = (q[0] / q[3] + 1f) / 2f * vw
                        oppSy = (1f - q[1] / q[3]) / 2f * vh
                        oppSr = vw * 0.07f
                        list.add(Dot(oppSx, oppSy, oppSr, 1))
                    } else oppSr = -1f

                    hp = 100 - 10 * oppHits
                    if (hp <= 0) result = 2
                    else if (100 - 10 * myHits <= 0) result = 1
                } else {
                    oppSr = -1f
                }
            } else {
                // Cùng phòng thật: vị trí hai máy tính theo mốc Cloud Anchor chung
                if (scanStartMs == 0L) scanStartMs = System.currentTimeMillis()
                val an = sharedAnchor
                if (an != null && sharedState == 3 && an.trackingState == TrackingState.TRACKING) {
                    val apose = an.pose
                    val relPos = apose.inverse().transformPoint(
                        floatArrayOf(cam.pose.tx(), cam.pose.ty(), cam.pose.tz()))
                    myPx = relPos[0]; myPy = relPos[1]; myPz = relPos[2]
                    myRdy = 1
                    if (oppConnected && oppRdy == 1 && result == 0) {
                        val wp = apose.transformPoint(floatArrayOf(oppPx, oppPy, oppPz))
                        val q = FloatArray(4)
                        Matrix.multiplyMV(q, 0, vp, 0, floatArrayOf(wp[0], wp[1], wp[2], 1f), 0)
                        if (q[3] > 0.2f) {
                            oppSx = (q[0] / q[3] + 1f) / 2f * vw
                            oppSy = (1f - q[1] / q[3]) / 2f * vh
                            oppSr = max(24f, 0.3f * p[5] * vh / 2f / q[3])
                            list.add(Dot(oppSx, oppSy, oppSr, 2, q[3]))
                        } else oppSr = -1f

                        hp = 100 - 10 * oppHits
                        if (hp <= 0) result = 2
                        else if (100 - 10 * myHits <= 0) result = 1
                    } else {
                        oppSr = -1f
                    }
                } else {
                    myRdy = 0
                    oppSr = -1f
                }
            }
            dots = list
        }
    }

    private fun fire() {
        glView.queueEvent {
            val m = mode
            val t = System.nanoTime()
            if (m == 0 || t - lastShot < 180_000_000L) return@queueEvent
            val cx = vw / 2f; val cy = vh / 2f
            if (m == 1) {
                if (hp <= 0 || won) return@queueEvent
                lastShot = t
                playShot()
                val hit = enemies
                    .filter { it.sr > 0 && hypot(it.sx - cx, it.sy - cy) < it.sr }
                    .minByOrNull { it.d }
                if (hit != null) {
                    hit.hp -= 1
                    if (hit.hp <= 0) {
                        enemies.remove(hit)
                        score++
                        onKill()
                    }
                }
            } else if (result == 0) {
                lastShot = t
                playShot()
                if (oppConnected && oppSr > 0f && hypot(oppSx - cx, oppSy - cy) < oppSr) myHits++
            }
        }
    }

    // ---------- Lớp vẽ: địch, tâm ngắm, thanh máu ----------
    inner class Overlay : View(this@MainActivity) {
        private val p = Paint(Paint.ANTI_ALIAS_FLAG)

        override fun onTouchEvent(e: MotionEvent): Boolean {
            if (e.action == MotionEvent.ACTION_DOWN) {
                if (mode == 1 && (hp <= 0 || won)) {
                    glView.queueEvent {
                        enemies.clear(); hp = 100; hpF = 100f; score = 0; alarmLevel = 0
                        level = startLevel; kills = 0; won = false; gameT = 0f; spawnT = 0f
                        bannerUntil = System.currentTimeMillis() + 2500L
                    }
                } else if (mode == 2 && result != 0) {
                    leaveGame()
                }
            }
            return true
        }

        private val gRect = RectF()
        private val gPath = Path()
        private val vigPaint = Paint()
        private var lastAlarmFx = 0L
        private var wasDead = false
        private var lastBiteFx = 0L

        override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
            val rad = hypot(w / 2f, h / 2f)
            vigPaint.shader = RadialGradient(w / 2f, h / 2f, rad,
                intArrayOf(Color.argb(0, 255, 0, 0), Color.argb(0, 255, 0, 0), Color.argb(240, 255, 0, 0)),
                floatArrayOf(0f, 0.5f, 1f), Shader.TileMode.CLAMP)
        }

        // Con ma dễ thương: thân trắng, mắt tròn, má hồng, bồng bềnh; bị ngắm trúng thì "giật mình"
        private fun drawGhost(c: Canvas, x0: Float, y: Float, r: Float, u: Float, aimed: Boolean, chewing: Boolean, hpLeft: Int = 1) {
            val t = (System.currentTimeMillis() % 100000L) / 1000f
            val x = x0 + (if (chewing) sin(t * 40f) * r * 0.03f else 0f)
            val bob = sin(t * 3f + x * 0.01f) * r * 0.06f
            val headR = r * 0.9f
            val bodyCy = y - r * 0.1f + bob
            val bottom = bodyCy + headR
            val waveH = headR * 0.12f

            gPath.reset()
            gRect.set(x - headR, bodyCy - headR, x + headR, bodyCy + headR)
            gPath.moveTo(x - headR, bodyCy)
            gPath.arcTo(gRect, 180f, 180f)
            gPath.lineTo(x + headR, bottom)
            val n = 3
            val w = 2f * headR / n
            var px = x + headR
            for (i in 0 until n) {
                val ctrlY = if (i % 2 == 0) bottom + waveH * 2f else bottom - waveH * 2f
                gPath.quadTo(px - w / 2f, ctrlY, px - w, bottom)
                px -= w
            }
            gPath.close()

            p.style = Paint.Style.FILL
            p.color = when (hpLeft) {
                1 -> Color.argb(245, 255, 255, 255)
                2 -> Color.argb(245, 226, 205, 255)
                else -> Color.argb(245, 196, 160, 240)
            }
            c.drawPath(gPath, p)
            p.style = Paint.Style.STROKE
            p.strokeWidth = 4f * u
            p.color = if (chewing) Color.rgb(255, 40, 40) else if (aimed) Color.rgb(255, 120, 150) else Color.rgb(170, 200, 255)
            c.drawPath(gPath, p)

            // mắt
            val ex = headR * 0.36f
            val ey = bodyCy - headR * 0.08f
            val er = headR * (if (aimed) 0.19f else 0.14f)
            p.style = Paint.Style.FILL
            p.color = Color.rgb(40, 40, 60)
            c.drawCircle(x - ex, ey, er, p)
            c.drawCircle(x + ex, ey, er, p)
            p.color = Color.WHITE
            c.drawCircle(x - ex + er * 0.3f, ey - er * 0.3f, er * 0.35f, p)
            c.drawCircle(x + ex + er * 0.3f, ey - er * 0.3f, er * 0.35f, p)

            if (chewing) {
                // lông mày giận dữ
                p.style = Paint.Style.STROKE
                p.strokeWidth = 4f * u
                p.color = Color.rgb(40, 40, 60)
                c.drawLine(x - ex - er * 1.3f, ey - er * 1.5f, x - ex + er * 1.3f, ey - er * 2.4f, p)
                c.drawLine(x + ex + er * 1.3f, ey - er * 1.5f, x + ex - er * 1.3f, ey - er * 2.4f, p)
                p.style = Paint.Style.FILL
            }

            // má hồng
            p.color = Color.argb(150, 255, 140, 170)
            c.drawCircle(x - headR * 0.62f, bodyCy + headR * 0.22f, headR * 0.14f, p)
            c.drawCircle(x + headR * 0.62f, bodyCy + headR * 0.22f, headR * 0.14f, p)

            // miệng
            if (chewing) {
                // miệng há ra ngậm vào liên tục, có răng
                val open = 0.5f + 0.5f * sin(t * 14f)
                p.style = Paint.Style.FILL
                p.color = Color.rgb(120, 10, 30)
                gRect.set(x - headR * 0.24f, bodyCy + headR * 0.05f, x + headR * 0.24f, bodyCy + headR * (0.18f + 0.3f * open))
                c.drawOval(gRect, p)
                p.color = Color.WHITE
                c.drawRect(x - headR * 0.16f, bodyCy + headR * 0.05f, x - headR * 0.06f, bodyCy + headR * 0.14f, p)
                c.drawRect(x + headR * 0.06f, bodyCy + headR * 0.05f, x + headR * 0.16f, bodyCy + headR * 0.14f, p)
            } else if (aimed) {
                p.color = Color.rgb(40, 40, 60)
                c.drawCircle(x, bodyCy + headR * 0.3f, headR * 0.1f, p)
            } else {
                p.style = Paint.Style.STROKE
                p.strokeWidth = 3.5f * u
                p.color = Color.rgb(40, 40, 60)
                gRect.set(x - headR * 0.14f, bodyCy + headR * 0.08f, x + headR * 0.14f, bodyCy + headR * 0.32f)
                c.drawArc(gRect, 0f, 180f, false, p)
                p.style = Paint.Style.FILL
            }
        }

        // Màn hình thắng sau khi vượt cả 12 cấp
        private fun drawVictory(c: Canvas, u: Float) {
            p.style = Paint.Style.FILL
            p.color = Color.argb(150, 0, 0, 0)
            c.drawRect(0f, 0f, width.toFloat(), height.toFloat(), p)
            drawGhost(c, width * 0.22f, height * 0.26f, 62f * u, u, false, false)
            drawGhost(c, width * 0.78f, height * 0.26f, 62f * u, u, false, false)
            center(c, "CHIẾN THẮNG!", height * 0.38f, 96f * u, Color.YELLOW)
            center(c, "Bạn đã vượt qua cả 12 cấp độ", height * 0.38f + 80f * u, 40f * u, Color.WHITE)
            center(c, "Điểm: $score", height * 0.38f + 150f * u, 52f * u, Color.GREEN)
            center(c, "Chạm để chơi lại", height * 0.38f + 220f * u, 38f * u, Color.LTGRAY)
        }

        // Ngôi mộ hiện lên khi người chơi chết
        private fun drawTomb(c: Canvas, u: Float, title: String, sub: String, hint: String) {
            val cx = width / 2f
            val tw = 380f * u
            val th = 520f * u
            val y0 = height * 0.40f - th / 2f
            val bottom = y0 + th
            val left = cx - tw / 2f
            val right = cx + tw / 2f

            // làm tối màn hình
            p.style = Paint.Style.FILL
            p.color = Color.argb(165, 0, 0, 0)
            c.drawRect(0f, 0f, width.toFloat(), height.toFloat(), p)

            // gò đất
            p.color = Color.rgb(105, 72, 44)
            gRect.set(cx - tw * 0.75f, bottom - 40f * u, cx + tw * 0.75f, bottom + 70f * u)
            c.drawOval(gRect, p)

            // bia mộ (đỉnh tròn)
            gPath.reset()
            gPath.moveTo(left, bottom)
            gPath.lineTo(left, y0 + tw / 2f)
            gRect.set(left, y0, right, y0 + tw)
            gPath.arcTo(gRect, 180f, 180f)
            gPath.lineTo(right, bottom)
            gPath.close()
            p.color = Color.rgb(160, 160, 172)
            c.drawPath(gPath, p)
            p.style = Paint.Style.STROKE
            p.strokeWidth = 8f * u
            p.color = Color.rgb(95, 95, 108)
            c.drawPath(gPath, p)

            // thập tự
            p.strokeWidth = 14f * u
            p.strokeCap = Paint.Cap.ROUND
            c.drawLine(cx, y0 + 50f * u, cx, y0 + 150f * u, p)
            c.drawLine(cx - 36f * u, y0 + 86f * u, cx + 36f * u, y0 + 86f * u, p)
            p.strokeCap = Paint.Cap.BUTT

            // chữ R.I.P
            p.style = Paint.Style.FILL
            p.color = Color.rgb(70, 70, 82)
            p.textSize = 92f * u
            p.textAlign = Paint.Align.CENTER
            p.isFakeBoldText = true
            c.drawText("R.I.P", cx, y0 + 262f * u, p)
            p.isFakeBoldText = false
            if (sub.isNotEmpty()) {
                p.textSize = 36f * u
                c.drawText(sub, cx, y0 + 330f * u, p)
            }
            p.textAlign = Paint.Align.LEFT

            // cỏ phía trước
            p.color = Color.rgb(60, 130, 60)
            gRect.set(cx - tw * 0.7f, bottom - 26f * u, cx + tw * 0.7f, bottom + 30f * u)
            c.drawOval(gRect, p)

            // con ma nhỏ đắc thắng bay trên mộ
            drawGhost(c, cx + tw * 0.62f, y0 + 40f * u, 62f * u, u, false, false)

            center(c, title, bottom + 120f * u, 50f * u, Color.WHITE)
            center(c, hint, bottom + 185f * u, 38f * u, Color.LTGRAY)
        }

        private fun bar(c: Canvas, x: Float, y: Float, w: Float, h: Float, pct: Int, col: Int, label: String, u: Float) {
            p.style = Paint.Style.FILL
            p.color = Color.DKGRAY; c.drawRect(x, y, x + w, y + h, p)
            p.color = col; c.drawRect(x, y, x + w * pct / 100f, y + h, p)
            p.color = Color.WHITE; p.textSize = 34f * u; p.textAlign = Paint.Align.LEFT
            c.drawText("$label: $pct%", x, y + h + 38f * u, p)
        }

        private fun center(c: Canvas, text: String, y: Float, size: Float, col: Int) {
            p.style = Paint.Style.FILL
            p.color = col; p.textSize = size; p.textAlign = Paint.Align.CENTER
            c.drawText(text, width / 2f, y, p)
            p.textAlign = Paint.Align.LEFT
        }

        private fun centerLines(c: Canvas, text: String, y: Float, size: Float, col: Int) {
            var yy = y
            for (line in text.split("\n")) {
                center(c, line, yy, size, col)
                yy += size * 1.35f
            }
        }

        private fun sharedHint(): String {
            if (!shared) return ""
            if (syncManual) {
                if (sharedState == 3) return if (oppRdy == 1) "" else "Đã đồng bộ!\nĐợi đối thủ bấm ĐỒNG BỘ..."
                return "Đứng sát cạnh đối thủ, cùng nhìn một hướng\nrồi CẢ HAI cùng bấm ĐỒNG BỘ"
            }
            if (sharedState == 3) {
                return if (oppRdy == 1) "" else "Đã đồng bộ mốc!\nĐợi đối thủ đồng bộ..."
            }
            if (isHost) {
                if (sharedState == 1) {
                    if (scanStartMs == 0L) return "Giữ máy, đợi camera nhận diện..."
                    val left = 8 - (System.currentTimeMillis() - scanStartMs) / 1000
                    return if (left > 0) "Đi quanh phòng, quét sàn và tường\nCòn ${left}s nữa mới đặt được mốc"
                    else "Đã quét đủ. Đứng chỗ dễ nhìn\nrồi bấm ĐẶT MỐC"
                }
                return "Đang tải mốc lên Google...\nGiữ yên máy, đừng che camera"
            }
            return if (sharedState == 1) "Đang chờ chủ phòng đặt mốc..."
            else "Hướng camera về khu vực chủ phòng đã quét\nvà đi quanh chậm rãi để nhận ra mốc"
        }

        override fun onDraw(c: Canvas) {
            val m = mode

            // Nút ĐẶT MỐC: chỉ chủ phòng, sau khi quét đủ 8 giây
            val showAnchor = m == 2 && shared && sharedState == 1 && (syncManual ||
                (isHost && scanStartMs != 0L && System.currentTimeMillis() - scanStartMs >= 8000L))
            val isShown = anchorBtn.visibility == View.VISIBLE
            if (showAnchor != isShown) {
                anchorBtn.post {
                    anchorBtn.text = if (syncManual) "ĐỒNG BỘ" else "ĐẶT MỐC"
                    anchorBtn.visibility = if (showAnchor) View.VISIBLE else View.GONE
                }
            }

            if (m != 0) {
                val u = width / 1080f
                val tNow = System.currentTimeMillis()
                val ts = (tNow % 100000L) / 1000f
                val lvl = if (m == 1 && hp > 0) alarmLevel else 0
                if (lvl > 0) {
                    // báo động đỏ: viền màn hình đỏ nhấp nháy, nhanh hơn khi ma đang gặm
                    val pulse = 0.55f + 0.45f * sin(ts * (if (lvl == 2) 12f else 6f))
                    val inten = if (lvl == 2) 1f else alarmInt * 0.75f
                    vigPaint.alpha = (255f * inten * pulse).toInt().coerceIn(0, 255)
                    c.drawRect(0f, 0f, width.toFloat(), height.toFloat(), vigPaint)
                    val gap = if (lvl == 2) 450L else 1000L
                    if (tNow - lastAlarmFx > gap) {
                        lastAlarmFx = tNow
                        alarmFx(lvl == 2)
                    }
                    if (lvl == 2 && tNow - lastBiteFx > 550L) {
                        lastBiteFx = tNow
                        playBite()
                    }
                }
                val dead = (m == 1 && hp <= 0) || (m == 2 && result == 2)
                if (dead && !wasDead) buzz(400L)
                wasDead = dead
                val aimX = width / 2f
                val aimY = height / 2f
                for (d in dots) {
                    if (d.kind == 2) {
                        p.style = Paint.Style.FILL
                        p.color = Color.argb(120, 40, 120, 255)
                        c.drawCircle(d.x, d.y, d.r, p)
                        p.style = Paint.Style.STROKE
                        p.strokeWidth = 5f * u
                        p.color = Color.rgb(90, 170, 255)
                        c.drawCircle(d.x, d.y, d.r, p)
                        p.style = Paint.Style.FILL
                        p.color = Color.WHITE
                        p.textSize = 30f * u
                        p.textAlign = Paint.Align.CENTER
                        c.drawText("ĐỐI THỦ " + String.format("%.1f", d.d) + "m", d.x, d.y - d.r - 14f * u, p)
                        p.textAlign = Paint.Align.LEFT
                    } else if (d.kind == 1) {
                        p.style = Paint.Style.FILL
                        p.color = Color.argb(210, 40, 120, 255)
                        c.drawCircle(d.x, d.y, d.r, p)
                    } else {
                        drawGhost(c, d.x, d.y, d.r, u, hypot(d.x - aimX, d.y - aimY) < d.r, d.kind == 3, d.hp)
                    }
                }

                if (lvl > 0) {
                    val ws = warns
                    for (w in ws) {
                        val len = sqrt(w.dx * w.dx + w.dy * w.dy)
                        val ux = if (len < 0.05f) 0f else w.dx / len
                        val uy = if (len < 0.05f) 1f else w.dy / len
                        val ax = width / 2f + ux * width * 0.36f
                        val ay = height / 2f + uy * height * 0.33f
                        val l2 = 48f * u
                        val wd = 30f * u
                        gPath.reset()
                        gPath.moveTo(ax + ux * l2, ay + uy * l2)
                        gPath.lineTo(ax - ux * l2 * 0.3f - uy * wd, ay - uy * l2 * 0.3f + ux * wd)
                        gPath.lineTo(ax - ux * l2 * 0.3f + uy * wd, ay - uy * l2 * 0.3f - ux * wd)
                        gPath.close()
                        p.style = Paint.Style.FILL
                        p.color = if (w.chewing) Color.rgb(255, 40, 40) else Color.rgb(255, 170, 0)
                        c.drawPath(gPath, p)
                    }
                    if (lvl == 2) {
                        val flash = sin(ts * 10f) > 0f
                        center(c, "CẢNH BÁO! MA ĐANG GẶM MÁU!", height * 0.2f, 46f * u,
                            if (flash) Color.WHITE else Color.rgb(255, 60, 60))
                    } else {
                        center(c, "Ma đang tới gần!", height * 0.2f, 42f * u, Color.YELLOW)
                    }
                }

                val cx = width / 2f; val cy = height / 2f
                p.color = Color.GREEN; p.style = Paint.Style.STROKE; p.strokeWidth = 4f * u
                c.drawCircle(cx, cy, 40f * u, p)
                c.drawLine(cx - 60f * u, cy, cx + 60f * u, cy, p)
                c.drawLine(cx, cy - 60f * u, cx, cy + 60f * u, p)

                val h = hp.coerceIn(0, 100)
                val myCol = if (h > 30) Color.GREEN else Color.RED
                if (m == 1) {
                    bar(c, 40f * u, 110f * u, 400f * u, 36f * u, h, myCol, "Máu", u)
                    p.color = Color.WHITE; p.textSize = 34f * u; p.style = Paint.Style.FILL
                    c.drawText("Điểm: $score", 40f * u, 110f * u + 36f * u + 80f * u, p)
                    c.drawText("Cấp $level/12", 40f * u, 272f * u, p)
                    p.color = Color.DKGRAY
                    c.drawRect(40f * u, 288f * u, 440f * u, 302f * u, p)
                    p.color = Color.rgb(255, 200, 0)
                    c.drawRect(40f * u, 288f * u, 40f * u + 400f * u * kills / KILLS_PER_LEVEL, 302f * u, p)
                    if (hp > 0 && !won && System.currentTimeMillis() < bannerUntil) {
                        center(c, "CẤP $level", height * 0.36f, 100f * u, Color.YELLOW)
                        center(c, levelHint(level), height * 0.36f + 70f * u, 38f * u, Color.WHITE)
                    }
                    if (won) drawVictory(c, u)
                    else if (hp <= 0) drawTomb(c, u, "BẠN BỊ MA GẶM MẤT RỒI!", "Cấp $level - $score điểm", "Chạm để chơi lại")
                } else {
                    bar(c, 40f * u, 110f * u, 400f * u, 36f * u, h, myCol, "Bạn", u)
                    val oh = (100 - 10 * myHits).coerceIn(0, 100)
                    bar(c, width - 440f * u, 110f * u, 400f * u, 36f * u, oh, Color.rgb(60, 140, 255), "Đối thủ", u)
                    center(c, "Phòng: $roomCode", 250f * u, 34f * u, Color.YELLOW)
                    if (result == 0 && !oppConnected) {
                        val l1 = if (isHost) "Chờ đối thủ vào phòng..." else "Đang chờ kết nối với chủ phòng..."
                        center(c, l1, height / 2f - 40f * u, 46f * u, Color.WHITE)
                        center(c, "Mã phòng: $roomCode", height / 2f + 30f * u, 56f * u, Color.YELLOW)
                    } else if (result == 0) {
                        val hint = sharedHint()
                        if (hint.isNotEmpty()) centerLines(c, hint, height * 0.3f, 38f * u, Color.WHITE)
                    }
                    if (result == 1) {
                        center(c, "BẠN THẮNG!", height / 2f, 90f * u, Color.GREEN)
                        center(c, "Chạm để về menu", height / 2f + 70f * u, 40f * u, Color.WHITE)
                    } else if (result == 2) {
                        drawTomb(c, u, "BẠN THUA RỒI!", "", "Chạm để về menu")
                    }
                    val err = sharedErr
                    if (err.isNotEmpty()) centerLines(c, err, height - 330f * u, 30f * u, Color.YELLOW)
                    val msg = netMsg
                    if (msg.isNotEmpty()) center(c, msg, height - 220f * u, 32f * u, Color.YELLOW)
                }
            }
            postInvalidateOnAnimation()
        }
    }
}
