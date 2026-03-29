-- ═══════════════════════════════════════════════════════════════════
--  King Legacy Boss Detector + Hydra Hunter v20
--  Sea 2 | Delta Executor (Android)
--
--  All-in-one: Scanner + Cycle Analysis + Auto Join + Auto Fight
--
--  Flow:
--    0. AUTO-PLAY: Press Play button on load, wait for character
--    1. SCAN: Fetch servers via Network API
--    2. ANALYZE: Calculate cycle/TTB per server
--    3. QUEUE: Sort & build top-10 queue (Hydra priority)
--    4. JOIN: Teleport ~5min before Hydra spawn
--    5. VERIFY: Read in-game timers (SKTimeLabel + HDImage)
--    6. DECIDE: Boss alive → FIGHT | HD cycle + close → WAIT | else → HOP
--    7. FIGHT: Position lock (Heartbeat CFrame) + SkillAction
--    8. CHEST: Auto teleport → chest after boss dies
--    9. STORE: Auto store fruit via VIM
--   10. HOP: Next server in queue, re-scan every 3min
--
--  Boss Cycle: SK1(0-63m) → SK2(63-126m) → SK3(126-189m) → HYDRA(189-252m)
--  Every 4th = Hydra. Full cycle = 252 minutes.
-- ═══════════════════════════════════════════════════════════════════

local Players = game:GetService("Players")
local TeleportService = game:GetService("TeleportService")
local HttpService = game:GetService("HttpService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local RunService = game:GetService("RunService")
local lp = Players.LocalPlayer
local PlaceID = game.PlaceId
if PlaceID == 0 then PlaceID = 15325001391 end

-- ─── Constants ──────────────────────────────────────────────────
local SK_CYCLE        = 63 * 60
local FULL_CYCLE      = 4 * SK_CYCLE
local HYDRA_OFFSET    = 3 * SK_CYCLE
local JOIN_EARLY_SEC  = 300
local MAX_WAIT_HD     = 360
local MAX_WAIT_SK     = 30
local RESCAN_INTERVAL = 180
local MAX_QUEUE       = 10
local SAFETY_MARGIN   = 60

local CONFIG_FILE  = "BossDetectorConfig.json"
local VISITED_FILE = "NotSameServers.json"
local MEMORY_FILE  = "HunterMemory.json"

local BOSS_NAMES   = { "HydraSeaKing", "SeaKing" }
local SWORD_NAMES  = { "Kioru V2", "KioruV2", "Kioru" }
local ISLAND_ANCHORS = { "HydraStand", "ClockTime" }
local CHEST_NAMES  = {
    "ChestSpawner", "Top", "Buttom",
    "SkullRetopo", "EyeRight", "EyeLeft",
    "ChestTop", "ChestBottum", "Dragon", "Wing",
}

local CHEST_SET = {}
for _, nm in ipairs(CHEST_NAMES) do CHEST_SET[nm] = true end
local ANCHOR_SET = {}
for _, an in ipairs(ISLAND_ANCHORS) do ANCHOR_SET[an] = true end

local WEBHOOKS = {
    HydraSeaKing = "",
    SeaKing      = "",
    Chest        = "",
}

local COL = {
    bg      = Color3.fromRGB(12, 12, 24),
    bgCard  = Color3.fromRGB(20, 20, 38),
    accent  = Color3.fromRGB(88, 140, 255),
    green   = Color3.fromRGB(50, 205, 120),
    red     = Color3.fromRGB(220, 55, 55),
    orange  = Color3.fromRGB(255, 180, 50),
    gold    = Color3.fromRGB(255, 195, 55),
    purple  = Color3.fromRGB(130, 80, 210),
    hydra   = Color3.fromRGB(200, 100, 255),
    text    = Color3.fromRGB(200, 200, 215),
    textSub = Color3.fromRGB(90, 90, 120),
    white   = Color3.fromRGB(255, 255, 255),
}

-- ─── State ──────────────────────────────────────────────────────
local isRunning       = false
local isFighting      = false
local isPostFight     = false
local isTeleporting   = false
local isScanning      = false

local autoHunt        = true
local autoFight       = true
local autoStore       = false
local hydraOnly       = true

local visitedServers  = {}
local serverMemory    = {}
local serverQueue     = {}
local fightPlatform   = nil
local posLockConn     = nil
local foundCode       = nil
local statusLockUntil = 0
local lastScanTime    = 0
local totalHops       = 0
local totalScans      = 0
local logLines        = {}
local notifiedJobs    = {}
local notifiedChestJobs = {}

local Network = nil
pcall(function()
    Network = require(
        ReplicatedStorage:WaitForChild("Chest", 10)
        :WaitForChild("Assets", 5)
        :WaitForChild("Modules", 5)
        :WaitForChild("Network", 5)
    )
end)

local setStatus, setChestStatus, setQueueInfo, addLog

-- ─── Auto-Play Button ──────────────────────────────────────────
local function autoPlayButton()
    local VIM = nil
    pcall(function() VIM = game:GetService("VirtualInputManager") end)

    for attempt = 1, 60 do
        if lp.Character and lp.Character:FindFirstChild("HumanoidRootPart") then
            print("[v20] Character loaded, auto-play done")
            return
        end

        local clicked = false
        pcall(function()
            local pg = lp.PlayerGui
            for _, sg in ipairs(pg:GetChildren()) do
                if not sg:IsA("ScreenGui") then continue end
                for _, desc in ipairs(sg:GetDescendants()) do
                    if desc:IsA("TextButton") or desc:IsA("ImageButton") then
                        local txt = ""
                        pcall(function() txt = desc.Text or "" end)
                        local upper = txt:upper()
                        if (upper == "PLAY" or upper == "START" or upper == "PLAY!" or
                            upper:find("^PLAY") or upper:find("TAP TO") or upper:find("ENTER")) then
                            if desc.Visible and desc.AbsoluteSize.X > 20 then
                                if VIM then
                                    local ap = desc.AbsolutePosition
                                    local as = desc.AbsoluteSize
                                    local gi = Vector2.new(0, 0)
                                    pcall(function() gi = game:GetService("GuiService"):GetGuiInset() end)
                                    local tx = ap.X + as.X / 2
                                    local ty = ap.Y + as.Y / 2 + gi.Y
                                    pcall(function()
                                        VIM:SendTouchEvent("1", 0, tx, ty, game)
                                        task.wait(0.05)
                                        VIM:SendTouchEvent("1", 2, tx, ty, game)
                                    end)
                                end
                                pcall(function()
                                    if desc:IsA("TextButton") then
                                        for _, conn in ipairs(getconnections(desc.MouseButton1Click)) do
                                            pcall(function() conn:Fire() end)
                                        end
                                        for _, conn in ipairs(getconnections(desc.Activated)) do
                                            pcall(function() conn:Fire() end)
                                        end
                                    end
                                end)
                                clicked = true
                                print("[v20] Auto-Play: clicked '" .. txt .. "'")
                            end
                        end
                    end
                end
            end
        end)

        if clicked then
            for _ = 1, 30 do
                if lp.Character and lp.Character:FindFirstChild("HumanoidRootPart") then
                    print("[v20] Character loaded after play click")
                    return
                end
                task.wait(0.5)
            end
        end

        task.wait(1)
    end
    print("[v20] Auto-play timeout, continuing anyway")
end

-- ─── Event-Driven Registries ────────────────────────────────────
local bossRegistry   = {}
local chestRegistry  = {}
local anchorRegistry = {}

local function tryRegister(obj)
    if obj:IsA("Model") then
        for _, bn in ipairs(BOSS_NAMES) do
            if obj.Name == bn then bossRegistry[obj] = bn; return end
        end
    end
    if obj:IsA("BasePart") then
        if CHEST_SET[obj.Name] then chestRegistry[obj] = true end
        if ANCHOR_SET[obj.Name] then anchorRegistry[obj] = obj.Name end
    end
    if obj:IsA("Model") and CHEST_SET[obj.Name] then
        chestRegistry[obj] = true
    end
end

for _, obj in ipairs(workspace:GetDescendants()) do tryRegister(obj) end
workspace.DescendantAdded:Connect(tryRegister)
workspace.DescendantRemoving:Connect(function(obj)
    bossRegistry[obj] = nil
    chestRegistry[obj] = nil
    anchorRegistry[obj] = nil
end)

-- ─── Helpers ────────────────────────────────────────────────────
local function getHRP()
    local c = lp.Character
    return c and c:FindFirstChild("HumanoidRootPart")
end

local function getHumanoid()
    local c = lp.Character
    return c and c:FindFirstChildOfClass("Humanoid")
end

local function fmt(sec)
    if not sec or sec < 0 then return "--:--" end
    sec = math.floor(sec)
    local m = math.floor(sec / 60)
    local s = sec % 60
    return string.format("%02d:%02d", m, s)
end

local function fmtLong(sec)
    if not sec or sec < 0 then return "--:--" end
    sec = math.floor(sec)
    local h = math.floor(sec / 3600)
    local m = math.floor((sec % 3600) / 60)
    local s = sec % 60
    if h > 0 then return string.format("%d:%02d:%02d", h, m, s) end
    return string.format("%02d:%02d", m, s)
end

local function log(msg)
    local line = os.date("%H:%M:%S") .. " " .. msg
    table.insert(logLines, line)
    if #logLines > 50 then table.remove(logLines, 1) end
    print("[v20] " .. line)
    pcall(function() addLog() end)
end

-- ─── Config ─────────────────────────────────────────────────────
local function loadConfig()
    pcall(function()
        if isfile and isfile(CONFIG_FILE) then
            local d = HttpService:JSONDecode(readfile(CONFIG_FILE))
            if d.autoHunt ~= nil then autoHunt = d.autoHunt end
            if d.autoFight ~= nil then autoFight = d.autoFight end
            if d.autoStore ~= nil then autoStore = d.autoStore end
            if d.hydraOnly ~= nil then hydraOnly = d.hydraOnly end
        end
    end)
end

local function saveConfig()
    pcall(function()
        writefile(CONFIG_FILE, HttpService:JSONEncode({
            autoHunt = autoHunt, autoFight = autoFight,
            autoStore = autoStore, hydraOnly = hydraOnly,
        }))
    end)
end

local function loadVisited()
    pcall(function()
        if isfile and isfile(VISITED_FILE) then
            for _, id in ipairs(HttpService:JSONDecode(readfile(VISITED_FILE))) do
                visitedServers[id] = true
            end
        end
    end)
end

local function saveVisited()
    pcall(function()
        local list = {}
        for id in pairs(visitedServers) do
            table.insert(list, id)
            if #list > 500 then break end
        end
        writefile(VISITED_FILE, HttpService:JSONEncode(list))
    end)
end

local function loadMemory()
    pcall(function()
        if isfile and isfile(MEMORY_FILE) then
            local d = HttpService:JSONDecode(readfile(MEMORY_FILE))
            if type(d) == "table" then
                for _, m in ipairs(d) do
                    if m.jobId then serverMemory[m.jobId] = m end
                end
            end
        end
    end)
end

local function saveMemory()
    pcall(function()
        local d = {}
        for _, m in pairs(serverMemory) do table.insert(d, m) end
        writefile(MEMORY_FILE, HttpService:JSONEncode(d))
    end)
end

-- ─── Cycle Analysis ─────────────────────────────────────────────
local function analyzeServer(createdAt)
    local age = os.time() - createdAt
    if age < 0 then age = 0 end
    local posInSK = age % SK_CYCLE
    local ttb = SK_CYCLE - posInSK
    local posInFull = age % FULL_CYCLE
    local cycleNum = math.floor(posInFull / SK_CYCLE) + 1
    local isHydra = (cycleNum == 4)
    local nextCycleNum = cycleNum < 4 and (cycleNum + 1) or 1
    local nextIsHydra = (nextCycleNum == 4)
    local cycle = isHydra and "HYDRA" or ("SK" .. cycleNum)
    return {
        age = age, ttb = ttb, cycleNum = cycleNum, cycle = cycle,
        isHydra = isHydra, nextIsHydra = nextIsHydra,
    }
end

local function scoreServer(info)
    local s = info.ttb
    if info.isHydra then s = s - 100000 end
    if info.nextIsHydra then s = s - 50000 end
    if info.isHydra and info.ttb <= JOIN_EARLY_SEC then s = s - 200000 end
    return s
end

-- ─── In-Game Timer Reading ──────────────────────────────────────
local function readTimers()
    local r = { sk = nil, hd = false, skRaw = "?" }
    pcall(function()
        local sea2 = lp.PlayerGui.MainGui.StarterFrame.LegacyPoseFrame.SecondSea
        local skL = sea2:FindFirstChild("SKTimeLabel")
        local hdI = sea2:FindFirstChild("HDImage")
        if skL then
            r.skRaw = skL.Text or "?"
            if r.skRaw:upper():find("UNLEASHED") then
                r.sk = "UNLEASHED"
            else
                local h, m, s = r.skRaw:match("(%d+):(%d+):(%d+)")
                if h then r.sk = tonumber(h)*3600 + tonumber(m)*60 + tonumber(s)
                else
                    local m2, s2 = r.skRaw:match("(%d+):(%d+)")
                    if m2 then r.sk = tonumber(m2)*60 + tonumber(s2) end
                end
            end
        end
        if hdI then r.hd = hdI.Visible == true end
    end)
    return r
end

-- ─── Boss Detection ─────────────────────────────────────────────
local function findBossModel()
    for model, bossName in pairs(bossRegistry) do
        if model.Parent then
            local h = model:FindFirstChildOfClass("Humanoid")
            if h and h.Health > 0 then return model, bossName end
        else
            bossRegistry[model] = nil
        end
    end
    return nil, nil
end

-- ─── Island Anchor ──────────────────────────────────────────────
local function findIslandAnchor()
    for part, anchorName in pairs(anchorRegistry) do
        if part.Parent then return part.Position, anchorName
        else anchorRegistry[part] = nil end
    end
    return nil, nil
end

-- ─── Chest Detection ────────────────────────────────────────────
local function detectTier(nameSet)
    if nameSet["Dragon"] or nameSet["Wing"] then return "T3 Dragon" end
    if (nameSet["ChestTop"] or nameSet["ChestBottum"]) and nameSet["SkullRetopo"] then return "T2" end
    if nameSet["ChestTop"] or nameSet["ChestBottum"] then return "T4?" end
    if nameSet["Top"] or nameSet["Buttom"] then return "T1" end
    return "?"
end

local function scanChestNear(center, radius)
    local nameSet, nameList = {}, {}
    local nearPart, bestDist = nil, math.huge
    for obj in pairs(chestRegistry) do
        if obj.Parent then
            local part = obj:IsA("BasePart") and obj or obj:FindFirstChildOfClass("BasePart")
            if part then
                local d = (part.Position - center).Magnitude
                if d <= radius then
                    local nm = obj.Name
                    if not nameSet[nm] then nameSet[nm] = true; table.insert(nameList, nm) end
                    if d < bestDist then bestDist = d; nearPart = part end
                end
            end
        else chestRegistry[obj] = nil end
    end
    if #nameList == 0 then return nil, {}, "?" end
    return nearPart and nearPart.Position or nil, nameList, detectTier(nameSet)
end

-- ─── Sword / Remotes ────────────────────────────────────────────
local function isSwordTool(tool)
    for _, sn in ipairs(SWORD_NAMES) do
        if tool.Name == sn or tool.Name:find(sn, 1, true) then return true end
    end
    return false
end

local function isSwordEquipped()
    local c = lp.Character; if not c then return false end
    for _, t in ipairs(c:GetChildren()) do
        if t:IsA("Tool") and isSwordTool(t) then return true end
    end
    return false
end

local function getEquippedSwordName()
    local c = lp.Character; if not c then return nil end
    for _, t in ipairs(c:GetChildren()) do
        if t:IsA("Tool") and isSwordTool(t) then return t.Name end
    end
    return nil
end

local function equipSword()
    local hum = getHumanoid(); if not hum then return false end
    local bp = lp:FindFirstChild("Backpack"); if not bp then return false end
    local sword = nil
    for _, sn in ipairs(SWORD_NAMES) do
        sword = bp:FindFirstChild(sn); if sword then break end
    end
    if not sword then
        local tools = {}
        for _, c in ipairs(bp:GetChildren()) do
            if c:IsA("Tool") then table.insert(tools, c) end
        end
        sword = tools[2] or tools[1]
    end
    if sword then
        pcall(function() hum:EquipTool(sword) end)
        task.wait(0.3)
        return true
    end
    return false
end

local function getSkillRemote()
    local rs = game:GetService("ReplicatedStorage")
    return rs:FindFirstChild("Chest") and
           rs.Chest:FindFirstChild("Remotes") and
           rs.Chest.Remotes:FindFirstChild("Functions") and
           rs.Chest.Remotes.Functions:FindFirstChild("SkillAction") or nil
end

local function getPhysicsRemote()
    local rs = game:GetService("ReplicatedStorage")
    return rs:FindFirstChild("Chest") and
           rs.Chest:FindFirstChild("Remotes") and
           rs.Chest.Remotes:FindFirstChild("Events") and
           rs.Chest.Remotes.Events:FindFirstChild("PhysicReplication") or nil
end

-- ─── Anti-Fall Platform ─────────────────────────────────────────
local function createFightPlatform(pos)
    if fightPlatform and fightPlatform.Parent then
        fightPlatform.CFrame = CFrame.new(pos - Vector3.new(0, 3, 0))
        return
    end
    if fightPlatform then pcall(function() fightPlatform:Destroy() end) end
    local p = Instance.new("Part")
    p.Size = Vector3.new(30, 1, 30)
    p.CFrame = CFrame.new(pos - Vector3.new(0, 3, 0))
    p.Anchored = true; p.CanCollide = true; p.Transparency = 1
    p.CanQuery = false; p.CanTouch = false; p.CastShadow = false
    p.Name = "_FightPlatform"; p.Parent = workspace
    fightPlatform = p
end

local function removeFightPlatform()
    if fightPlatform then pcall(function() fightPlatform:Destroy() end); fightPlatform = nil end
end

-- ─── Position Lock ──────────────────────────────────────────────
local function stopPosLock()
    if posLockConn then pcall(function() posLockConn:Disconnect() end); posLockConn = nil end
end

local function startPosLock(getBossHRP)
    stopPosLock()
    local offset = Vector3.new(3, 0, 0)
    posLockConn = RunService.Heartbeat:Connect(function()
        if not isFighting then stopPosLock(); return end
        local hrp = getHRP()
        local bhrp = getBossHRP()
        if hrp and bhrp and bhrp.Parent then
            hrp.CFrame = CFrame.new(bhrp.Position + offset, bhrp.Position)
            hrp.Velocity = Vector3.new(0, 0, 0)
            pcall(function() hrp.AssemblyLinearVelocity = Vector3.new(0, 0, 0) end)
        end
    end)
end

local function restoreMovement()
    stopPosLock()
    removeFightPlatform()
    local hum = getHumanoid()
    if hum then
        pcall(function() hum.WalkSpeed = 16 end)
        pcall(function() hum.JumpPower = 50 end)
        pcall(function() hum.JumpHeight = 7.2 end)
    end
end

-- ─── Discord ────────────────────────────────────────────────────
local function sendBossDiscord(bossName, jobId)
    local url = WEBHOOKS[bossName]; if not url or url == "" then return end
    local key = jobId .. "_" .. bossName; if notifiedJobs[key] then return end
    notifiedJobs[key] = true
    task.spawn(function()
        pcall(function()
            local dn = bossName == "HydraSeaKing" and "Hydra Sea King" or "Sea King"
            request({
                Url = url, Method = "POST",
                Headers = { ["Content-Type"] = "application/json" },
                Body = HttpService:JSONEncode({ embeds = {{ title = "Boss: " .. dn,
                    description = jobId .. "\n```\n" .. jobId .. "\n```",
                    color = bossName == "HydraSeaKing" and 0x8B00FF or 0x0080FF,
                    footer = { text = "Boss Detector v20" }
                }}})
            })
        end)
    end)
end

local function sendChestDiscord(jobId, tier, nameList)
    local url = WEBHOOKS.Chest; if not url or url == "" then return end
    if notifiedChestJobs[jobId] then return end
    notifiedChestJobs[jobId] = true
    task.spawn(function()
        pcall(function()
            request({
                Url = url, Method = "POST",
                Headers = { ["Content-Type"] = "application/json" },
                Body = HttpService:JSONEncode({ embeds = {{ title = "Chest: " .. tier,
                    description = jobId .. "\nParts: " .. table.concat(nameList, ", "),
                    color = tier:find("T3") and 0xFF4500 or 0xFFD700,
                    footer = { text = "Boss Detector v20" }
                }}})
            })
        end)
    end)
end

-- ─── Auto Store Fruit ───────────────────────────────────────────
local isStoring = false

local function getStoreCount()
    local cnt = -1
    pcall(function()
        local ps = lp:FindFirstChild("PlayerStats")
        if ps then
            local fs = ps:FindFirstChild("FruitStore")
            if fs and fs:IsA("StringValue") then
                if fs.Value == "" then cnt = 0
                else
                    local d = HttpService:JSONDecode(fs.Value)
                    if type(d) == "table" then local c = 0; for _ in pairs(d) do c = c + 1 end; cnt = c end
                end
            end
        end
    end)
    return cnt
end

local function storeSingleFruit(fruit)
    if not autoStore or not fruit or not fruit.Parent then return false end
    local hum = lp.Character and lp.Character:FindFirstChildOfClass("Humanoid")
    if not hum then return false end
    local VIM = nil; pcall(function() VIM = game:GetService("VirtualInputManager") end)
    if not VIM then return false end
    local gi = Vector2.new(0, 0); pcall(function() gi = game:GetService("GuiService"):GetGuiInset() end)
    local countBefore = getStoreCount()
    pcall(function() hum:EquipTool(fruit) end); task.wait(0.3)
    local scx = workspace.CurrentCamera.ViewportSize.X / 2
    local scy = workspace.CurrentCamera.ViewportSize.Y / 2
    pcall(function()
        VIM:SendTouchEvent("1", 0, scx, scy, game); task.wait(0.03)
        VIM:SendTouchEvent("1", 2, scx, scy, game)
    end)
    local eb = nil
    for _ = 1, 20 do eb = lp.PlayerGui:FindFirstChild("EatFruitBecky"); if eb then break end; task.wait(0.05) end
    if not eb then
        pcall(function()
            for _, c in ipairs(getconnections(fruit.Activated)) do pcall(function() c:Fire() end) end
        end)
        for _ = 1, 10 do eb = lp.PlayerGui:FindFirstChild("EatFruitBecky"); if eb then break end; task.wait(0.05) end
    end
    if not eb then return false end
    pcall(function() local nc = eb:FindFirstChild("NoClick"); if nc then nc.Value = false end end)
    local dlg = eb:FindFirstChild("Dialogue")
    local collectBtn = dlg and dlg:FindFirstChild("Collect")
    if not collectBtn then
        for _ = 1, 6 do task.wait(0.05); dlg = eb:FindFirstChild("Dialogue"); collectBtn = dlg and dlg:FindFirstChild("Collect"); if collectBtn then break end end
    end
    if not collectBtn then return false end
    local ap = collectBtn.AbsolutePosition; local as = collectBtn.AbsoluteSize
    pcall(function()
        VIM:SendTouchEvent("1", 0, ap.X + as.X/2, ap.Y + as.Y/2 + gi.Y, game); task.wait(0.03)
        VIM:SendTouchEvent("1", 2, ap.X + as.X/2, ap.Y + as.Y/2 + gi.Y, game)
    end)
    for _ = 1, 15 do if getStoreCount() > countBefore then return true end; task.wait(0.05) end
    return getStoreCount() > countBefore
end

local function autoStoreFruits()
    if not autoStore or isStoring then return end
    isStoring = true
    task.spawn(function()
        local bp = lp:FindFirstChild("Backpack")
        if bp then
            for _, t in ipairs(bp:GetChildren()) do
                if not autoStore then break end
                if t:IsA("Tool") and t.Name:find("Fruit") then
                    log("Storing " .. t.Name)
                    storeSingleFruit(t); task.wait(0.1)
                end
            end
        end
        pcall(function()
            local hum2 = lp.Character and lp.Character:FindFirstChildOfClass("Humanoid")
            if hum2 then
                local bp2 = lp:FindFirstChild("Backpack")
                if bp2 then for _, t in ipairs(bp2:GetChildren()) do
                    if t:IsA("Tool") and isSwordTool(t) then hum2:EquipTool(t); break end
                end end
            end
        end)
        isStoring = false
    end)
end

local function startFruitWatcher()
    local function watch(container)
        if not container then return end
        container.ChildAdded:Connect(function(child)
            if not autoStore then return end
            if child:IsA("Tool") and child.Name:find("Fruit") then
                task.wait(0.3); autoStoreFruits()
            end
        end)
    end
    local bp = lp:FindFirstChild("Backpack"); if bp then watch(bp) end
    if lp.Character then watch(lp.Character) end
    lp.CharacterAdded:Connect(function(ch)
        watch(ch)
        task.wait(1)
        local newBp = lp:FindFirstChild("Backpack"); if newBp then watch(newBp) end
    end)
end

-- ─── Chest Teleport ─────────────────────────────────────────────
local function goToNearbyChest(bossPos)
    setStatus("Searching chest...", COL.gold, 3)
    setChestStatus("Waiting for chest...")
    local chestPos, nameList, tier = nil, {}, "?"
    for attempt = 1, 20 do
        chestPos, nameList, tier = scanChestNear(bossPos, 1500)
        if chestPos then break end
        setChestStatus("Waiting... (" .. attempt .. "s)")
        task.wait(1)
    end
    if not chestPos then setChestStatus("No chest found"); return end
    local hrp = getHRP()
    if hrp then hrp.CFrame = CFrame.new(chestPos + Vector3.new(0, 4, 0)) end
    setChestStatus("Chest [" .. tier .. "]: " .. table.concat(nameList, ", "))
    sendChestDiscord(game.JobId, tier, nameList)
    log("Chest [" .. tier .. "]!")
    task.wait(3)
    autoStoreFruits()
end

-- ─── Auto Fight (Position Lock) ─────────────────────────────────
local function startFight(boss)
    if isFighting then return end
    isFighting = true; isPostFight = false

    task.spawn(function()
        local bossHRP = boss:FindFirstChild("HumanoidRootPart")
        local savedBossPos = bossHRP and bossHRP.Position or nil
        local bossName = bossRegistry[boss] or "Boss"
        log("Fight: " .. bossName)

        task.spawn(function()
            while isFighting and isRunning do
                if not isSwordEquipped() then equipSword() end
                task.wait(0.5)
            end
        end)

        if bossHRP then createFightPlatform(bossHRP.Position) end

        local hum = getHumanoid()
        if hum then
            pcall(function() hum.WalkSpeed = 0 end)
            pcall(function() hum.JumpPower = 0 end)
            pcall(function() hum.JumpHeight = 0 end)
        end

        if bossHRP then
            local hrp = getHRP()
            if hrp then hrp.CFrame = CFrame.new(bossHRP.Position + Vector3.new(3, 0, 0), bossHRP.Position) end
        end

        startPosLock(function() return boss:FindFirstChild("HumanoidRootPart") end)
        setStatus("Fighting " .. bossName .. "!", COL.orange, 2)

        local VIM = nil; pcall(function() VIM = game:GetService("VirtualInputManager") end)
        local timerZ, timerX, physAccum = 0, 1, 0
        local cx = workspace.CurrentCamera.ViewportSize.X / 2
        local cy = workspace.CurrentCamera.ViewportSize.Y / 2
        local skillRemote = getSkillRemote()
        local physRemote = getPhysicsRemote()

        while isFighting and isRunning do
            local dt = task.wait(0.1)

            if bossHRP and bossHRP.Parent then
                savedBossPos = bossHRP.Position
                createFightPlatform(bossHRP.Position)
            end

            local bossHum = boss:FindFirstChildOfClass("Humanoid")
            if not bossHum or bossHum.Health <= 0 then
                isFighting = false; isPostFight = true
                restoreMovement()
                setStatus("Boss defeated!", COL.green, 3)
                log(bossName .. " defeated!")

                if savedBossPos then goToNearbyChest(savedBossPos) end

                task.wait(5)
                local bossAgain, _ = findBossModel()
                if bossAgain and isRunning then
                    log("Boss alive again — resuming")
                    isPostFight = false
                    startFight(bossAgain)
                    return
                end

                isPostFight = false

                if autoHunt and isRunning then
                    task.wait(2)
                    return
                end
                return
            end

            local swordName = getEquippedSwordName()
            if skillRemote and swordName and bossHRP and bossHRP.Parent then
                pcall(function()
                    skillRemote:InvokeServer("SW_" .. swordName .. "_M1",
                        { MouseHit = CFrame.new(bossHRP.Position) })
                end)
            elseif VIM then
                pcall(function()
                    VIM:SendMouseButtonEvent(cx, cy, 0, true, game, 1)
                    task.wait(0.05)
                    VIM:SendMouseButtonEvent(cx, cy, 0, false, game, 1)
                end)
            end

            timerZ = timerZ + dt
            if timerZ >= 2 then
                timerZ = 0
                if skillRemote and swordName and bossHRP and bossHRP.Parent then
                    pcall(function()
                        local a = { Type = "Down", MouseHit = CFrame.new(bossHRP.Position) }
                        skillRemote:InvokeServer("SW_" .. swordName .. "_Z", a)
                        task.wait(0.1); a.Type = "Up"
                        skillRemote:InvokeServer("SW_" .. swordName .. "_Z", a)
                    end)
                end
            end

            timerX = timerX + dt
            if timerX >= 2 then
                timerX = 0
                if skillRemote and swordName and bossHRP and bossHRP.Parent then
                    pcall(function()
                        local a = { Type = "Down", MouseHit = CFrame.new(bossHRP.Position) }
                        skillRemote:InvokeServer("SW_" .. swordName .. "_X", a)
                        task.wait(0.1); a.Type = "Up"
                        skillRemote:InvokeServer("SW_" .. swordName .. "_X", a)
                    end)
                end
            end

            physAccum = physAccum + dt
            if physAccum >= 0.2 then
                physAccum = 0
                local hrp = getHRP()
                if physRemote and hrp then
                    pcall(function() physRemote:FireServer(hrp.CFrame) end)
                end
            end
        end

        isFighting = false; isPostFight = false
        restoreMovement()
    end)
end

-- ─── Server Scanning + Queue ────────────────────────────────────
local function fetchServers()
    if not Network then return {} end
    local best = {}
    for i = 1, 3 do
        local ok, data = pcall(function()
            return Network:InvokeServer("GetServerLists")
        end)
        if ok and data and #data > #best then
            best = data
            if #best > 50 then break end
        end
        if i < 3 then task.wait(1.5) end
    end
    return best
end

local function buildQueue()
    if isScanning then return end
    isScanning = true
    setStatus("Scanning servers...", COL.accent, 2)

    local rawServers = fetchServers()
    if #rawServers == 0 then
        isScanning = false
        log("Scan: 0 servers (Network fail?)")
        return
    end

    totalScans = totalScans + 1
    lastScanTime = tick()
    local now = os.time()

    local pool = {}
    for _, s in ipairs(rawServers) do
        if s.JobId and s.JobId ~= game.JobId and s.CreatedAt then
            if not visitedServers[s.JobId] then
                local info = analyzeServer(s.CreatedAt)
                local score = scoreServer(info)

                local dominated = false
                if hydraOnly and not info.isHydra and not info.nextIsHydra then
                    dominated = true
                end

                if not dominated then
                    table.insert(pool, {
                        jobId = s.JobId,
                        name = s.Name or "?",
                        createdAt = s.CreatedAt,
                        playerCount = s.PlayerCount or 0,
                        region = s.Region or "?",
                        age = info.age, ttb = info.ttb,
                        cycle = info.cycle, cycleNum = info.cycleNum,
                        isHydra = info.isHydra, nextIsHydra = info.nextIsHydra,
                        score = score,
                    })
                    serverMemory[s.JobId] = {
                        jobId = s.JobId, name = s.Name or "?",
                        createdAt = s.CreatedAt, savedAt = now,
                        cycle = info.cycle, isHydra = info.isHydra, ttb = info.ttb,
                    }
                end
            end
        end
    end

    table.sort(pool, function(a, b) return a.score < b.score end)

    serverQueue = {}
    for i = 1, math.min(#pool, MAX_QUEUE) do
        table.insert(serverQueue, pool[i])
    end

    saveMemory()

    local hdCount = 0
    for _, s in ipairs(serverQueue) do if s.isHydra then hdCount = hdCount + 1 end end
    log("Scan #" .. totalScans .. ": " .. #rawServers .. " srv → queue=" .. #serverQueue .. " (HD=" .. hdCount .. ")")
    setStatus("Queue: " .. #serverQueue .. " servers", COL.green, 3)
    pcall(function() setQueueInfo(serverQueue) end)
    isScanning = false
end

-- ─── Smart Hop ──────────────────────────────────────────────────
local teleportFailed = false
TeleportService.TeleportInitFailed:Connect(function(player)
    if player == lp then teleportFailed = true; isTeleporting = false end
end)

local function smartHop()
    if isTeleporting or isFighting then return false end

    if #serverQueue == 0 then
        buildQueue()
        if #serverQueue == 0 then
            visitedServers = {}
            log("No queue, reset visited")
            buildQueue()
            if #serverQueue == 0 then return false end
        end
    end

    local target = table.remove(serverQueue, 1)
    if not target then return false end

    local freshInfo = analyzeServer(target.createdAt)
    target.ttb = freshInfo.ttb
    target.cycle = freshInfo.cycle
    target.isHydra = freshInfo.isHydra

    visitedServers[target.jobId] = true
    saveVisited()
    totalHops = totalHops + 1
    isTeleporting = true
    teleportFailed = false

    local tag = target.isHydra and " [HYDRA]" or (" [" .. target.cycle .. "]")
    setStatus("Hop → " .. target.name .. tag, COL.accent, 5)
    log("Hop #" .. totalHops .. " → " .. target.name .. tag .. " TTB=" .. fmt(target.ttb))
    pcall(function() setQueueInfo(serverQueue) end)

    task.wait(0.5)
    local ok = pcall(function()
        TeleportService:TeleportToPlaceInstance(PlaceID, target.jobId, lp)
    end)

    if not ok then isTeleporting = false; return false end
    task.wait(1)
    if teleportFailed then isTeleporting = false; return false end
    task.wait(10)
    isTeleporting = false
    return true
end

-- ─── Pre-Spawned Chest Check ────────────────────────────────────
local function checkPreSpawnedChest()
    task.wait(3)
    if not isRunning then return end
    local islandPos, anchorName = findIslandAnchor()
    if not islandPos then return end
    local boss, _ = findBossModel()
    if boss then return end
    local chestPos, nameList, tier = scanChestNear(islandPos, 1500)
    if not chestPos then return end
    setChestStatus("Pre-spawned chest! [" .. tier .. "]")
    sendChestDiscord(game.JobId, tier, nameList)
    log("Pre-spawned chest [" .. tier .. "]!")
    if autoFight and not isFighting then
        isPostFight = true
        local hrp = getHRP()
        if hrp then hrp.CFrame = CFrame.new(chestPos + Vector3.new(0, 4, 0)) end
        task.wait(5)
        autoStoreFruits()
        task.wait(2)
        isPostFight = false
    end
end

-- ─── Chest Scanner Task ────────────────────────────────────────
local lastChestKey = nil
local function startChestScanTask()
    task.spawn(function()
        while true do
            task.wait(3)
            if not isRunning then continue end
            local islandPos, anchorName = findIslandAnchor()
            if not islandPos then lastChestKey = nil; continue end
            local _, nameList, tier = scanChestNear(islandPos, 1500)
            if #nameList > 0 then
                local key = table.concat(nameList, ",")
                if key ~= lastChestKey then
                    lastChestKey = key
                    setChestStatus("Chest [" .. tier .. "] near " .. anchorName)
                    sendChestDiscord(game.JobId, tier, nameList)
                end
            else
                lastChestKey = nil
                setChestStatus("No chest near " .. anchorName)
            end
        end
    end)
end

-- ─── Decision Engine ────────────────────────────────────────────
local function evaluate()
    local timers = readTimers()
    local boss, bossName = findBossModel()

    if boss and bossName then
        return "FIGHT", boss, bossName, timers
    end

    if timers.sk == "UNLEASHED" then
        return "WAIT_SPAWN", nil, nil, timers
    end

    if type(timers.sk) == "number" then
        local adjusted = timers.sk - SAFETY_MARGIN
        if adjusted < 0 then adjusted = 0 end
        if timers.hd and adjusted <= MAX_WAIT_HD then
            return "WAIT_HYDRA", nil, nil, timers
        end
        if not timers.hd and adjusted <= MAX_WAIT_SK then
            return "WAIT_SK", nil, nil, timers
        end
        return "HOP", nil, nil, timers
    end

    return "HOP", nil, nil, timers
end

-- ─── Main Loop ──────────────────────────────────────────────────
local function mainLoop()
    task.wait(2)
    buildQueue()

    while true do
        task.wait(1)
        if not isRunning then continue end
        if isFighting or isPostFight or isTeleporting then continue end

        if tick() - lastScanTime > RESCAN_INTERVAL and not isScanning then
            task.spawn(buildQueue)
        end

        if not autoHunt then
            local boss, bossName = findBossModel()
            if boss and bossName then
                foundCode = game.JobId
                sendBossDiscord(bossName, game.JobId)
                setStatus("Boss: " .. (bossName == "HydraSeaKing" and "HYDRA" or "Sea King"), COL.green)
                if autoFight and not isFighting then startFight(boss) end
            else
                setStatus("No boss (hunt OFF)", COL.textSub)
            end
            continue
        end

        local action, boss, bossName, timers = evaluate()

        if action == "FIGHT" then
            foundCode = game.JobId
            sendBossDiscord(bossName, game.JobId)
            local dn = bossName == "HydraSeaKing" and "HYDRA" or "Sea King"
            setStatus("Boss: " .. dn .. "!", COL.green, 3)
            log("Boss: " .. dn)
            if autoFight then startFight(boss) end

        elseif action == "WAIT_SPAWN" then
            setStatus("Boss spawning!", COL.gold, 2)
            log("Boss spawning (UNLEASHED)")

            for _ = 1, 30 do
                task.wait(1)
                if not isRunning then break end
                local b, bn = findBossModel()
                if b and bn then
                    foundCode = game.JobId
                    sendBossDiscord(bn, game.JobId)
                    setStatus("Boss: " .. bn, COL.green, 3)
                    if autoFight then startFight(b) end
                    break
                end
            end

        elseif action == "WAIT_HYDRA" then
            local ttb = type(timers.sk) == "number" and timers.sk or 0
            setStatus("HYDRA in " .. fmt(ttb) .. " — waiting", COL.hydra, 2)

        elseif action == "WAIT_SK" then
            local ttb = type(timers.sk) == "number" and timers.sk or 0
            setStatus("SK in " .. fmt(ttb), COL.text, 2)

        elseif action == "HOP" then
            local info = ""
            if type(timers.sk) == "number" then
                info = " (SK " .. fmt(timers.sk) .. ")"
            end
            setStatus("Too far" .. info .. " — hopping", COL.textSub, 2)
            task.wait(1)
            smartHop()
        end
    end
end


-- ═══════════════════════════════════════════════════════════════════
--  GUI v20 — LUNAR Sidebar + Slide Toggles + Queue Tab
-- ═══════════════════════════════════════════════════════════════════

pcall(function()
    local old = lp.PlayerGui:FindFirstChild("BossDetectorGui")
    if old then old:Destroy() end
    old = game:GetService("CoreGui"):FindFirstChild("BossDetectorGui")
    if old then old:Destroy() end
end)

local gui = Instance.new("ScreenGui")
gui.Name = "BossDetectorGui"
gui.ResetOnSpawn = false
gui.DisplayOrder = 999
gui.IgnoreGuiInset = true
local _guiOk = pcall(function() gui.Parent = game:GetService("CoreGui") end)
if not _guiOk then gui.Parent = lp.PlayerGui end

local Z = { bg = 190, side = 191, sideBtn = 192, content = 192, elem = 193, knob = 194 }

local floatBtn = Instance.new("TextButton")
floatBtn.Size = UDim2.new(0, 36, 0, 28)
floatBtn.Position = UDim2.new(0, 6, 0, 6)
floatBtn.BackgroundColor3 = COL.hydra
floatBtn.TextColor3 = COL.white
floatBtn.Text = "BD"
floatBtn.TextSize = 10
floatBtn.Font = Enum.Font.GothamBold
floatBtn.ZIndex = 200
floatBtn.Parent = gui
Instance.new("UICorner", floatBtn).CornerRadius = UDim.new(0, 6)

local SIDE_W = 70
local W, H = 350, 310
local main = Instance.new("Frame")
main.Size = UDim2.new(0, W, 0, H)
main.Position = UDim2.new(0, 6, 0, 40)
main.BackgroundColor3 = Color3.fromRGB(14, 14, 24)
main.BackgroundTransparency = 0.02
main.BorderSizePixel = 0
main.Active = true; main.Draggable = true; main.Visible = true
main.ZIndex = Z.bg; main.Parent = gui
Instance.new("UICorner", main).CornerRadius = UDim.new(0, 10)
local ms = Instance.new("UIStroke", main); ms.Color = Color3.fromRGB(60, 40, 100); ms.Thickness = 1

local sidebar = Instance.new("Frame")
sidebar.Size = UDim2.new(0, SIDE_W, 1, 0)
sidebar.BackgroundColor3 = Color3.fromRGB(10, 10, 18)
sidebar.BorderSizePixel = 0; sidebar.ZIndex = Z.side; sidebar.Parent = main
Instance.new("UICorner", sidebar).CornerRadius = UDim.new(0, 10)
local sideClip = Instance.new("Frame")
sideClip.Size = UDim2.new(0, 10, 1, 0)
sideClip.Position = UDim2.new(1, -10, 0, 0)
sideClip.BackgroundColor3 = Color3.fromRGB(10, 10, 18)
sideClip.BorderSizePixel = 0; sideClip.ZIndex = Z.side; sideClip.Parent = sidebar

local titleLbl = Instance.new("TextLabel")
titleLbl.Size = UDim2.new(1, 0, 0, 26)
titleLbl.BackgroundTransparency = 1
titleLbl.Text = "BD v20"
titleLbl.TextColor3 = COL.hydra
titleLbl.TextSize = 10
titleLbl.Font = Enum.Font.GothamBold
titleLbl.ZIndex = Z.sideBtn; titleLbl.Parent = sidebar

local tabs = {
    { n = "Live",   i = ">" },
    { n = "Queue",  i = "Q" },
    { n = "Config", i = "C" },
    { n = "Log",    i = "L" },
}
local tabBtns = {}
local tabPages = {}

for idx, tab in ipairs(tabs) do
    local tb = Instance.new("TextButton")
    tb.Size = UDim2.new(1, 0, 0, 24)
    tb.Position = UDim2.new(0, 0, 0, 26 + (idx - 1) * 26)
    tb.BackgroundColor3 = idx == 1 and Color3.fromRGB(30, 25, 45) or Color3.fromRGB(10, 10, 18)
    tb.BackgroundTransparency = idx == 1 and 0 or 1
    tb.TextColor3 = idx == 1 and COL.hydra or COL.textSub
    tb.Text = " " .. tab.i .. " " .. tab.n
    tb.TextSize = 9; tb.Font = Enum.Font.GothamBold
    tb.TextXAlignment = Enum.TextXAlignment.Left
    tb.BorderSizePixel = 0; tb.ZIndex = Z.sideBtn; tb.Parent = sidebar
    tabBtns[idx] = tb
end

local closeSide = Instance.new("TextButton")
closeSide.Size = UDim2.new(1, -8, 0, 18)
closeSide.Position = UDim2.new(0, 4, 1, -22)
closeSide.BackgroundColor3 = Color3.fromRGB(40, 20, 20)
closeSide.TextColor3 = COL.red; closeSide.Text = "Close"
closeSide.TextSize = 8; closeSide.Font = Enum.Font.GothamBold
closeSide.ZIndex = Z.sideBtn; closeSide.Parent = sidebar
Instance.new("UICorner", closeSide).CornerRadius = UDim.new(0, 4)

local contentFrame = Instance.new("Frame")
contentFrame.Size = UDim2.new(1, -SIDE_W, 1, 0)
contentFrame.Position = UDim2.new(0, SIDE_W, 0, 0)
contentFrame.BackgroundTransparency = 1; contentFrame.BorderSizePixel = 0
contentFrame.ZIndex = Z.content; contentFrame.ClipsDescendants = true; contentFrame.Parent = main

local function makeScrollPage(idx)
    local pg = Instance.new("ScrollingFrame")
    pg.Size = UDim2.new(1, 0, 1, 0)
    pg.CanvasSize = UDim2.new(0, 0, 0, 0)
    pg.AutomaticCanvasSize = Enum.AutomaticSize.Y
    pg.ScrollBarThickness = 2; pg.ScrollBarImageColor3 = COL.hydra
    pg.BackgroundTransparency = 1; pg.BorderSizePixel = 0
    pg.Visible = idx == 1; pg.ZIndex = Z.elem; pg.Parent = contentFrame
    local lay = Instance.new("UIListLayout", pg)
    lay.Padding = UDim.new(0, 3); lay.SortOrder = Enum.SortOrder.LayoutOrder
    local pad = Instance.new("UIPadding", pg)
    pad.PaddingLeft = UDim.new(0, 8); pad.PaddingRight = UDim.new(0, 6)
    pad.PaddingTop = UDim.new(0, 6); pad.PaddingBottom = UDim.new(0, 6)
    tabPages[idx] = pg; return pg
end
for i = 1, #tabs do makeScrollPage(i) end

local activeTab = 1
local function switchTab(idx)
    activeTab = idx
    for i, btn in ipairs(tabBtns) do
        btn.BackgroundColor3 = i == idx and Color3.fromRGB(30, 25, 45) or Color3.fromRGB(10, 10, 18)
        btn.BackgroundTransparency = i == idx and 0 or 1
        btn.TextColor3 = i == idx and COL.hydra or COL.textSub
        tabPages[i].Visible = i == idx
    end
end
for i, btn in ipairs(tabBtns) do
    btn.MouseButton1Click:Connect(function() switchTab(i) end)
end

local _ord = { 0, 0, 0, 0 }

local function mkLabel(pg, text, col, bold, sz)
    _ord[pg] = _ord[pg] + 1
    local lbl = Instance.new("TextLabel")
    lbl.Size = UDim2.new(1, 0, 0, 0); lbl.AutomaticSize = Enum.AutomaticSize.Y
    lbl.BackgroundTransparency = 1; lbl.Text = text
    lbl.TextColor3 = col or COL.text; lbl.TextSize = sz or 10
    lbl.Font = bold and Enum.Font.GothamBold or Enum.Font.Gotham
    lbl.TextXAlignment = Enum.TextXAlignment.Left; lbl.TextWrapped = true
    lbl.LayoutOrder = _ord[pg]; lbl.ZIndex = Z.elem; lbl.Parent = tabPages[pg]
    return lbl
end

local function mkBtn(pg, text, col, h)
    _ord[pg] = _ord[pg] + 1
    local btn = Instance.new("TextButton")
    btn.Size = UDim2.new(1, 0, 0, h or 24)
    btn.BackgroundColor3 = col or COL.bgCard; btn.TextColor3 = COL.white
    btn.Text = text; btn.TextSize = 9; btn.Font = Enum.Font.GothamBold
    btn.LayoutOrder = _ord[pg]; btn.ZIndex = Z.elem; btn.Parent = tabPages[pg]
    Instance.new("UICorner", btn).CornerRadius = UDim.new(0, 5)
    return btn
end

local function mkSlideToggle(pg, text, default, onColor)
    _ord[pg] = _ord[pg] + 1
    local TRACK_W, TRACK_H, KNOB_SZ = 36, 18, 14
    local onCol = onColor or COL.green
    local row = Instance.new("Frame")
    row.Size = UDim2.new(1, 0, 0, 22); row.BackgroundTransparency = 1
    row.LayoutOrder = _ord[pg]; row.ZIndex = Z.elem; row.Parent = tabPages[pg]
    local lbl = Instance.new("TextLabel")
    lbl.Size = UDim2.new(1, -(TRACK_W+6), 1, 0); lbl.BackgroundTransparency = 1
    lbl.Text = text; lbl.TextColor3 = COL.text; lbl.TextSize = 10
    lbl.Font = Enum.Font.Gotham; lbl.TextXAlignment = Enum.TextXAlignment.Left
    lbl.ZIndex = Z.elem; lbl.Parent = row
    local track = Instance.new("TextButton")
    track.Size = UDim2.new(0, TRACK_W, 0, TRACK_H)
    track.Position = UDim2.new(1, -TRACK_W, 0.5, -TRACK_H/2)
    track.BackgroundColor3 = default and onCol or Color3.fromRGB(45, 45, 65)
    track.Text = ""; track.AutoButtonColor = false; track.ZIndex = Z.elem; track.Parent = row
    Instance.new("UICorner", track).CornerRadius = UDim.new(1, 0)
    local knob = Instance.new("Frame")
    knob.Size = UDim2.new(0, KNOB_SZ, 0, KNOB_SZ)
    local offX, onX = 2, TRACK_W - KNOB_SZ - 2
    knob.Position = UDim2.new(0, default and onX or offX, 0.5, -KNOB_SZ/2)
    knob.BackgroundColor3 = COL.white; knob.ZIndex = Z.knob; knob.Parent = track
    Instance.new("UICorner", knob).CornerRadius = UDim.new(1, 0)
    local state = default or false
    local function apply(on)
        track.BackgroundColor3 = on and onCol or Color3.fromRGB(45, 45, 65)
        knob.Position = UDim2.new(0, on and onX or offX, 0.5, -KNOB_SZ/2)
    end
    track.MouseButton1Click:Connect(function() state = not state; apply(state) end)
    return {
        getState = function() return state end,
        setState = function(v) state = v; apply(state) end,
        onToggle = function(cb) track.MouseButton1Click:Connect(function() cb(state) end) end,
    }
end

local function mkSpacer(pg, h)
    _ord[pg] = _ord[pg] + 1
    local sp = Instance.new("Frame")
    sp.Size = UDim2.new(1, 0, 0, h or 4); sp.BackgroundTransparency = 1
    sp.LayoutOrder = _ord[pg]; sp.ZIndex = Z.elem; sp.Parent = tabPages[pg]
end

local function mkHdr(pg, text)
    _ord[pg] = _ord[pg] + 1
    local lbl = Instance.new("TextLabel")
    lbl.Size = UDim2.new(1, 0, 0, 14); lbl.BackgroundTransparency = 1
    lbl.Text = text; lbl.TextColor3 = COL.hydra; lbl.TextSize = 8
    lbl.Font = Enum.Font.GothamBold; lbl.TextXAlignment = Enum.TextXAlignment.Left
    lbl.LayoutOrder = _ord[pg]; lbl.ZIndex = Z.elem; lbl.Parent = tabPages[pg]
end

-- ═════════ PAGE 1: LIVE ═════════
mkHdr(1, "STATUS")
local statusLbl = mkLabel(1, "Loading...", COL.text, true, 11)
local chestLbl = mkLabel(1, "Chest: --", COL.gold, false, 9)
local timerLbl = mkLabel(1, "Timer: --", COL.textSub, false, 9)
mkSpacer(1, 4)
mkHdr(1, "STATS")
local statsLbl = mkLabel(1, "Scans: 0 | Hops: 0", COL.textSub, false, 9)
mkSpacer(1, 4)
mkHdr(1, "SERVER CODE")
local codeLbl = mkLabel(1, "--", COL.gold, true, 10)
local btnCopy = mkBtn(1, "Copy Code", Color3.fromRGB(30, 55, 120))
btnCopy.Visible = false
mkSpacer(1, 4)
mkHdr(1, "QUICK JOIN")
_ord[1] = _ord[1] + 1
local codeBox = Instance.new("TextBox")
codeBox.Size = UDim2.new(1, 0, 0, 24)
codeBox.BackgroundColor3 = Color3.fromRGB(16, 16, 30)
codeBox.TextColor3 = COL.white; codeBox.PlaceholderText = "Paste code..."
codeBox.PlaceholderColor3 = COL.textSub; codeBox.Text = ""
codeBox.TextSize = 9; codeBox.Font = Enum.Font.Gotham; codeBox.ClearTextOnFocus = false
codeBox.LayoutOrder = _ord[1]; codeBox.ZIndex = Z.elem; codeBox.Parent = tabPages[1]
Instance.new("UICorner", codeBox).CornerRadius = UDim.new(0, 5)
local btnJoinMan = mkBtn(1, "Join Manual", COL.purple)

-- ═════════ PAGE 2: QUEUE ═════════
mkHdr(2, "SERVER QUEUE")
local queueLbl = mkLabel(2, "(scanning...)", COL.textSub, false, 9)
mkSpacer(2, 4)
local btnRescan = mkBtn(2, "Rescan Now", Color3.fromRGB(40, 30, 70))
local btnHopNow = mkBtn(2, "Hop Now", Color3.fromRGB(40, 50, 90))

-- ═════════ PAGE 3: CONFIG ═════════
mkHdr(3, "AUTOMATION")
local huntToggle  = mkSlideToggle(3, "Auto Hunt (scan+hop)", true, COL.hydra)
local fightToggle = mkSlideToggle(3, "Auto Fight", true, COL.orange)
local storeToggle = mkSlideToggle(3, "Auto Store Fruit", false, COL.gold)
local hdOnlyToggle = mkSlideToggle(3, "Hydra Only", true, COL.purple)

mkSpacer(3, 6)
mkHdr(3, "MANUAL")
local btnEquip = mkBtn(3, "Equip Sword", Color3.fromRGB(50, 40, 80))

mkSpacer(3, 6)
mkHdr(3, "DATA")
local btnResetVisited = mkBtn(3, "Reset Visited", Color3.fromRGB(60, 30, 30))
local btnClearMem = mkBtn(3, "Clear Memory", Color3.fromRGB(60, 30, 30))
local btnCopyJob = mkBtn(3, "Copy JobId", Color3.fromRGB(30, 40, 70))

mkSpacer(3, 4)
mkLabel(3, "Boss Detector + Hunter v20", COL.hydra, true, 9)
mkLabel(3, "Scan+Cycle+Fight+Chest+Store", COL.textSub, false, 8)

-- ═════════ PAGE 4: LOG ═════════
mkHdr(4, "ACTIVITY LOG")
local logLbl = mkLabel(4, "(no activity)", COL.textSub, false, 8)

-- ═════════ WIRE UP ═════════
setStatus = function(txt, color, lockSecs)
    if tick() < statusLockUntil and (not lockSecs or lockSecs == 0) then return end
    statusLbl.Text = txt; statusLbl.TextColor3 = color or COL.text
    if lockSecs and lockSecs > 0 then statusLockUntil = tick() + lockSecs end
end

local function forceStatus(txt, color)
    statusLockUntil = 0; setStatus(txt, color)
end

setChestStatus = function(txt) chestLbl.Text = txt end

addLog = function()
    logLbl.Text = table.concat(logLines, "\n")
end

setQueueInfo = function(queue)
    if #queue == 0 then queueLbl.Text = "(empty — rescan needed)"; return end
    local lines = {}
    for i, s in ipairs(queue) do
        local freshInfo = analyzeServer(s.createdAt)
        local tag = freshInfo.isHydra and " [HD]" or (" [" .. freshInfo.cycle .. "]")
        table.insert(lines, i .. ". " .. s.name .. tag .. " TTB=" .. fmt(freshInfo.ttb))
    end
    queueLbl.Text = table.concat(lines, "\n")
end

floatBtn.MouseButton1Click:Connect(function() main.Visible = not main.Visible end)
closeSide.MouseButton1Click:Connect(function() main.Visible = false end)

huntToggle.onToggle(function(on) autoHunt = on; saveConfig() end)
fightToggle.onToggle(function(on)
    autoFight = on
    if not on then isFighting = false; isPostFight = false; restoreMovement() end
    saveConfig()
end)
storeToggle.onToggle(function(on)
    autoStore = on; saveConfig()
    if on then task.spawn(autoStoreFruits) end
end)
hdOnlyToggle.onToggle(function(on) hydraOnly = on; saveConfig() end)

btnHopNow.MouseButton1Click:Connect(function()
    if not isTeleporting then task.spawn(smartHop) end
end)
btnEquip.MouseButton1Click:Connect(function() task.spawn(equipSword) end)
btnRescan.MouseButton1Click:Connect(function()
    if not isScanning then task.spawn(buildQueue) end
end)

btnCopy.MouseButton1Click:Connect(function()
    if foundCode then
        pcall(function() setclipboard(foundCode) end)
        btnCopy.Text = "Copied!"; task.delay(2, function() btnCopy.Text = "Copy Code" end)
    end
end)

btnJoinMan.MouseButton1Click:Connect(function()
    local code = codeBox.Text
    if code ~= "" then
        forceStatus("Joining...", COL.purple)
        pcall(function() TeleportService:TeleportToPlaceInstance(PlaceID, code, lp) end)
    else forceStatus("Enter code!", COL.red) end
end)

btnResetVisited.MouseButton1Click:Connect(function()
    visitedServers = {}; pcall(function() writefile(VISITED_FILE, "[]") end)
    log("Visited reset!")
end)

btnClearMem.MouseButton1Click:Connect(function()
    serverMemory = {}; pcall(function() writefile(MEMORY_FILE, "[]") end)
    log("Memory cleared!")
end)

btnCopyJob.MouseButton1Click:Connect(function()
    pcall(function() setclipboard(game.JobId) end)
    btnCopyJob.Text = "Copied!"; task.delay(2, function() btnCopyJob.Text = "Copy JobId" end)
end)

task.spawn(function()
    local lastCode = nil
    while true do
        local timers = readTimers()
        local hdTag = timers.hd and " [HD!]" or ""
        timerLbl.Text = "Timer: SK=" .. timers.skRaw .. hdTag
        statsLbl.Text = "Scans: " .. totalScans .. " | Hops: " .. totalHops .. " | Q: " .. #serverQueue
        if foundCode ~= lastCode then
            lastCode = foundCode
            if foundCode then codeLbl.Text = foundCode; btnCopy.Visible = true end
        end
        task.wait(1)
    end
end)

-- ═══════════════════════════════════════════════════════════════════
--  START
-- ═══════════════════════════════════════════════════════════════════
loadConfig()
loadVisited()
loadMemory()

huntToggle.setState(autoHunt)
fightToggle.setState(autoFight)
storeToggle.setState(autoStore)
hdOnlyToggle.setState(hydraOnly)

setStatus("Auto-Play...", COL.accent)
log("Waiting for character (auto-play)...")
autoPlayButton()

isRunning = true
task.spawn(mainLoop)
task.spawn(startChestScanTask)
task.spawn(checkPreSpawnedChest)
startFruitWatcher()
if autoStore then task.spawn(autoStoreFruits) end

setStatus("v20 ready!", COL.green, 3)
log("v20 active! All systems go.")
print("[BossDetector v20] Active. Tap 'BD' to open menu.")
